import PlanesThroughCube.Count

open Finset
namespace Cube

section
variable (W : ℕ → ℕ → ℕ → ℝ) (m : ℕ) (c₁ c₂ c T : ℝ)

/-- The weight of the cells `(u,v,k)` with `c k < T - c₁ (u+e₁) - c₂ (v+e₂) ≤ c (k+1)`. -/
noncomputable def S (e₁ e₂ : ℝ) : ℝ :=
  ∑ u ∈ range (8 * m), ∑ v ∈ range (8 * m), ∑ k ∈ range (8 * m), W (u / m) (v / m) (k / m) *
    ind (c * k < T - c₁ * (u + e₁) - c₂ * (v + e₂) ∧ T - c₁ * (u + e₁) - c₂ * (v + e₂) ≤ c * (k + 1))

/-- The end of the half-plane under the wall `k` at the height `y`. -/
noncomputable def En (k : ℕ) (y : ℝ) : ℝ := (T - c * (k * m) - c₂ * y) / c₁

/-- The squares that give the integral of the weight over the plane. -/
noncomputable def zz (p q k : ℕ) : ℝ := sq (T - m * (c₁ * p + c₂ * q + c * k))

noncomputable def Ar : ℝ := ∑ p ∈ range 8, ∑ q ∈ range 8, ∑ k ∈ range 9, jump W p q k *
  (zz m c₁ c₂ c T p q k - zz m c₁ c₂ c T (p + 1) q k - zz m c₁ c₂ c T p (q + 1) k
    + zz m c₁ c₂ c T (p + 1) (q + 1) k)
end

variable {W : ℕ → ℕ → ℕ → ℝ} {m : ℕ} {c₁ c₂ c T : ℝ}

theorem S_eq (h8 : ∀ p q, W p q 8 = 0) (hc : 0 < c) (h1 : 0 < c₁) (e₁ e₂ : ℝ) :
    S W m c₁ c₂ c T e₁ e₂ = ∑ q ∈ range 8, ∑ s ∈ range m, ∑ k ∈ range 9, ∑ p ∈ range 8,
      jump W p q k * cnt m e₁ (En m c₁ c₂ c T k ((q * m + s : ℕ) + e₂) - p * m) := by
  unfold S
  have a : ∀ u v : ℕ, ∑ k ∈ range (8 * m), W (u / m) (v / m) (k / m) *
      ind (c * k < T - c₁ * (u + e₁) - c₂ * (v + e₂) ∧ T - c₁ * (u + e₁) - c₂ * (v + e₂) ≤ c * (k + 1))
      = ∑ k ∈ range 9, jump W (u / m) (v / m) k *
        ind (c * (k * m) < T - c₁ * (u + e₁) - c₂ * (v + e₂)) :=
    fun u v => column (fun k => W (u / m) (v / m) k) (h8 _ _) hc _
  simp only [a]
  rw [sum_comm, sum_blocks m (fun v => ∑ u ∈ range (8 * m), ∑ k ∈ range 9, jump W (u / m) (v / m) k *
        ind (c * (k * m) < T - c₁ * (u + e₁) - c₂ * (v + e₂)))]
  refine sum_congr rfl fun q _ => sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_blocks m (fun u => jump W (u / m) ((q * m + s) / m) k *
        ind (c * (k * m) < T - c₁ * (u + e₁) - c₂ * ((q * m + s : ℕ) + e₂)))]
  refine sum_congr rfl fun p _ => ?_
  unfold cnt
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [block_div (mem_range.1 hs), block_div (mem_range.1 hr)]
  congr 1
  apply ind_congr
  unfold En
  refine Iff.trans ?_ lt_sub_iff_add_lt.symm
  rw [lt_div_iff₀ h1]
  push_cast
  constructor <;> intro h <;> linarith

/-- The column of blocks that contains the end `x`. -/
noncomputable def colm (m : ℕ) (x : ℝ) : ℤ := ⌈x / m⌉ - 1

/-- `|jump|` in column `g`, and `0` outside the cube. -/
noncomputable def aj (W : ℕ → ℕ → ℕ → ℝ) (q k : ℕ) (g : ℤ) : ℝ :=
  if 0 ≤ g ∧ g < 8 then |jump W g.toNat q k| else 0

theorem one_col (hm : 0 < m) (q k : ℕ) (x : ℝ) {φ : ℝ → ℝ}
    (h0 : ∀ x, x ≤ 0 ∨ (m : ℝ) < x → φ x = 0) (h1 : ∀ x, |φ x| ≤ 1) :
    ∑ p ∈ range 8, jump W p q k * φ (x - p * m) ≤ aj W q k (colm m x) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ p : ℕ, (p : ℤ) ≠ colm m x → φ (x - p * m) = 0 := by
    intro p hp
    apply h0
    by_contra hc
    push Not at hc
    apply hp
    unfold colm
    have : ⌈x / m⌉ = (p : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hm']; linarith
      · rw [div_le_iff₀ hm']; linarith
    omega
  unfold aj
  split_ifs with h
  · have hg : (((colm m x).toNat : ℕ) : ℤ) = colm m x := Int.toNat_of_nonneg h.1
    rw [sum_eq_single_of_mem (colm m x).toNat (by rw [mem_range]; omega)]
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (h1 _)
    · intro p _ hp
      rw [key p (by intro hh; apply hp; omega), mul_zero]
  · rw [sum_eq_zero]
    intro p hp
    rw [mem_range] at hp
    rw [key p (by intro hh; apply h; omega), mul_zero]

set_option maxHeartbeats 800000 in
/-- Lemma 1 of the written proof for one kind of corner, both directions added. -/
theorem core (hm : 0 < m) (h8 : ∀ p q, W p q 8 = 0) (hc : 0 < c) (h2 : 0 < c₂) (h21 : c₂ ≤ c₁)
    {P Q : ℕ → ℕ → ℝ} {R : ℕ → ℝ} (hP0 : ∀ q k, 0 ≤ P q k) (hQ0 : ∀ q k, 0 ≤ Q q k)
    (hP : ∀ p < 8, ∀ q < 8, ∀ k < 9, jump W p q k ≤ P q k)
    (hQ : ∀ p < 8, ∀ q < 8, ∀ k < 9, -jump W p q k ≤ Q q k)
    (hP' : ∀ p < 8, ∀ q < 8, ∀ k < 9, jump W p q k ≤ P p k)
    (hQ' : ∀ p < 8, ∀ q < 8, ∀ k < 9, -jump W p q k ≤ Q p k)
    (hR : ∀ q < 8, ∀ y : ℝ, ∑ k ∈ range 9, aj W q k (colm m (En m c₁ c₂ c T k y)) ≤ R q)
    {e e' : ℝ} (he : (e = 0 ∧ e' = 1) ∨ (e = 1 ∧ e' = 0)) :
    S W m c₁ c₂ c T e 0 + S W m c₁ c₂ c T e' 1 ≤ Ar W m c₁ c₂ c T / (c₁ * c₂)
      + 5 / 4 * (∑ q ∈ range 8, ∑ k ∈ range 9, (P q k + Q q k)) + (m - 1) * ∑ q ∈ range 8, R q := by
  have h1 : 0 < c₁ := lt_of_lt_of_le h2 h21
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set d := c₂ / c₁ with hd
  have hd0 : 0 < d := div_pos h2 h1
  have hd1 : d ≤ 1 := (div_le_one h1).2 h21
  -- the ends go down by `d`
  have hE : ∀ (k : ℕ) (y t : ℝ), En m c₁ c₂ c T k (y + t) = En m c₁ c₂ c T k y - t * d := by
    intro k y t; unfold En; rw [hd]; field_simp; ring
  -- rounding
  let A : ℝ → ℕ → ℕ → ℝ := fun e q y => ∑ k ∈ range 9, ∑ p ∈ range 8,
    jump W p q k * rho m e (En m c₁ c₂ c T k y - p * m)
  have hA0 : ∀ q < 8, ∀ y, A 0 q y ≤ ∑ k ∈ range 9, P q k := by
    intro q hq y
    refine sum_le_sum fun k hk => ?_
    have := one_hit (N := 8) (E := En m c₁ c₂ c T k y) (φ := rho m 0) (g := fun p => jump W p q k) hm'
      zero_le_one (hP0 q k) (fun x hx => rho_out m (Or.inl rfl) hx) (rho_zero m)
      (fun p hp => hP p hp q hq k (mem_range.1 hk))
    rwa [mul_one] at this
  have hA1 : ∀ q < 8, ∀ y, A 1 q y ≤ ∑ k ∈ range 9, Q q k := by
    intro q hq y
    refine sum_le_sum fun k hk => ?_
    have := one_hit (N := 8) (E := En m c₁ c₂ c T k y) (φ := fun x => -rho m 1 x)
      (g := fun p => -jump W p q k) hm' zero_le_one (hQ0 q k)
      (fun x hx => by rw [rho_out m (Or.inr rfl) hx, neg_zero])
      (fun x => by have := rho_one m x; constructor <;> linarith)
      (fun p hp => hQ p hp q hq k (mem_range.1 hk))
    simp only [neg_mul_neg] at this
    rwa [mul_one] at this
  have hA2 : ∀ q < 8, ∀ y, A e q y + A e' q y ≤ R q := by
    intro q hq y
    refine le_trans ?_ (hR q hq y)
    have : A e q y + A e' q y = ∑ k ∈ range 9, ∑ p ∈ range 8, jump W p q k *
        (fun x => rho m 0 x + rho m 1 x) (En m c₁ c₂ c T k y - p * m) := by
      simp only [A, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
    rw [this]
    refine sum_le_sum fun k _ => one_col (W := W) hm q k (En m c₁ c₂ c T k y)
      (φ := fun x => rho m 0 x + rho m 1 x) ?_ ?_
    · intro x hx
      simp only [rho_out m (Or.inl rfl) hx, rho_out m (Or.inr rfl) hx, add_zero]
    · intro x
      have a := rho_zero m x
      have b := rho_one m x
      simp only [abs_le]; constructor <;> linarith
  have hround : ∀ q < 8, ∑ s ∈ range m, (A e q (q * m + s) + A e' q (q * m + s + 1)) ≤
      ∑ k ∈ range 9, (P q k + Q q k) + (m - 1) * R q := by
    intro q hq
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    rw [sum_add_distrib, sum_range_succ' (fun s => A e q (q * (M + 1) + s)),
      sum_range_succ (fun s => A e' q (q * (M + 1) + s + 1))]
    have a : ∑ s ∈ range M, A e q (q * (M + 1) + (s + 1)) +
        ∑ s ∈ range M, A e' q (q * (M + 1) + s + 1) ≤ M * R q := by
      rw [← sum_add_distrib]
      calc _ ≤ ∑ s ∈ range M, R q := sum_le_sum fun s _ => hA2 q hq (q * (M + 1) + (s + 1))
        _ = M * R q := by simp
    have b : A e q (q * (M + 1) + 0) + A e' q (q * (M + 1) + M + 1) ≤
        ∑ k ∈ range 9, (P q k + Q q k) := by
      rw [sum_add_distrib]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact add_le_add (hA0 q hq _) (hA1 q hq _)
      · rw [add_comm]; exact add_le_add (hA0 q hq _) (hA1 q hq _)
    push_cast
    linarith
  -- trapezoid
  let x : ℕ → ℕ → ℕ → ℝ := fun k p v => En m c₁ c₂ c T k v - p * m
  have htrap : ∑ k ∈ range 9, ∑ p ∈ range 8, ∑ v ∈ range (8 * m), jump W p (v / m) k *
      (trap d (x k p v) - trap d (x k p v - m)) ≤
      1 / 4 * ∑ q ∈ range 8, ∑ k ∈ range 9, (P q k + Q q k) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hv : ∀ v < 8 * m, v / m < 8 := fun v hv => Nat.div_lt_of_lt_mul (by linarith)
    have hx : ∀ v : ℕ, x k p v = (En m c₁ c₂ c T k 0 - p * m) - v * d := by
      intro v
      have := hE k 0 v
      rw [zero_add] at this
      simp only [x, this]; ring
    have a := one_hit (N := 8 * m) (E := En m c₁ c₂ c T k 0 - p * m) (φ := trap d)
      (g := fun v => jump W p (v / m) k) hd0 (by norm_num) (hP0 p k) (fun y hy => trap_out hd0 hy)
      (trap_in hd0 hd1) (fun v h => hP' p (mem_range.1 hp) _ (hv v h) k (mem_range.1 hk))
    have b := one_hit (N := 8 * m) (E := En m c₁ c₂ c T k 0 - p * m - m) (φ := trap d)
      (g := fun v => -jump W p (v / m) k) hd0 (by norm_num) (hQ0 p k) (fun y hy => trap_out hd0 hy)
      (trap_in hd0 hd1) (fun v h => hQ' p (mem_range.1 hp) _ (hv v h) k (mem_range.1 hk))
    have e : ∑ v ∈ range (8 * m), jump W p (v / m) k * (trap d (x k p v) - trap d (x k p v - m)) =
        ∑ v ∈ range (8 * m), jump W p (v / m) k * trap d (En m c₁ c₂ c T k 0 - p * m - v * d) +
        ∑ v ∈ range (8 * m), -jump W p (v / m) k * trap d (En m c₁ c₂ c T k 0 - p * m - m - v * d) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [hx, show En m c₁ c₂ c T k 0 - p * m - v * d - m = En m c₁ c₂ c T k 0 - p * m - m - v * d by ring]
      ring
    rw [e]; linarith
  -- area
  let Sq : ℝ → ℝ := fun y => sq y - sq (y - m)
  have harea : ∑ k ∈ range 9, ∑ p ∈ range 8, ∑ v ∈ range (8 * m), jump W p (v / m) k *
      ((Sq (x k p v) - Sq (x k p (v + 1))) / d) = Ar W m c₁ c₂ c T / (c₁ * c₂) := by
    unfold Ar
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (s := range 8) (t := range 9), sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_blocks m (fun v => jump W p (v / m) k * ((Sq (x k p v) - Sq (x k p (v + 1))) / d)), sum_div]
    refine sum_congr rfl fun q _ => ?_
    have a : ∀ s ∈ range m, jump W p ((q * m + s) / m) k *
        ((Sq (x k p (q * m + s)) - Sq (x k p (q * m + s + 1))) / d) =
        jump W p q k / d * (Sq (x k p (q * m + s)) - Sq (x k p (q * m + (s + 1)))) := by
      intro s hs
      rw [block_div (mem_range.1 hs), ← add_assoc]; ring
    rw [sum_congr rfl a, ← mul_sum, sum_range_sub' (fun s => Sq (x k p (q * m + s)))]
    have b : ∀ u : ℕ, Sq (x k p (u * m)) = (zz m c₁ c₂ c T p u k - zz m c₁ c₂ c T (p + 1) u k) / c₁ ^ 2 := by
      intro u
      have b1 : x k p (u * m) = (T - m * (c₁ * p + c₂ * u + c * k)) / c₁ := by
        simp only [x, En]; push_cast; field_simp; ring
      have b2 : x k p (u * m) - m = (T - m * (c₁ * (p + 1 : ℕ) + c₂ * u + c * k)) / c₁ := by
        rw [b1]; push_cast; field_simp; ring
      simp only [Sq]
      rw [b2, b1, sq_div _ h1, sq_div _ h1]
      unfold zz; ring
    rw [add_zero, show q * m + m = (q + 1) * m by ring, b, b, hd]
    field_simp
    ring
  -- together
  rw [S_eq h8 hc h1, S_eq h8 hc h1, ← sum_add_distrib]
  have split : ∀ q ∈ range 8, (∑ s ∈ range m, ∑ k ∈ range 9, ∑ p ∈ range 8,
        jump W p q k * cnt m e (En m c₁ c₂ c T k ((q * m + s : ℕ) + 0) - p * m)) +
      (∑ s ∈ range m, ∑ k ∈ range 9, ∑ p ∈ range 8,
        jump W p q k * cnt m e' (En m c₁ c₂ c T k ((q * m + s : ℕ) + 1) - p * m)) =
      ∑ s ∈ range m, (A e q (q * m + s) + A e' q (q * m + s + 1)) +
      ∑ s ∈ range m, ∑ k ∈ range 9, ∑ p ∈ range 8, jump W p ((q * m + s) / m) k *
        ((trap d (x k p (q * m + s)) - trap d (x k p (q * m + s) - m)) +
          (Sq (x k p (q * m + s)) - Sq (x k p (q * m + s + 1))) / d) := by
    intro q _
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    simp only [A]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [block_div (mem_range.1 hs)]
    have c1 : x k p (q * m + s + 1) = x k p (q * m + s) - d := by
      simp only [x]; push_cast; rw [hE]; ring
    have c2 : ∀ y, trap d y - trap d (y - m) + (Sq y - Sq (y - d)) / d = cl m y + cl m (y - d) := by
      intro y
      simp only [trap, Sq, cl_eq]
      rw [show y - d - (m : ℝ) = y - m - d by ring]; ring
    rw [c1, c2, ← c1]
    simp only [rho, x]
    push_cast
    rw [add_zero]
    ring
  rw [sum_congr rfl split, sum_add_distrib]
  have r1 := sum_le_sum (s := range 8) (fun q hq => hround q (mem_range.1 hq))
  rw [sum_add_distrib, ← mul_sum] at r1
  have r2 : ∑ q ∈ range 8, ∑ s ∈ range m, ∑ k ∈ range 9, ∑ p ∈ range 8, jump W p ((q * m + s) / m) k *
        ((trap d (x k p (q * m + s)) - trap d (x k p (q * m + s) - m)) +
          (Sq (x k p (q * m + s)) - Sq (x k p (q * m + s + 1))) / d) =
      ∑ k ∈ range 9, ∑ p ∈ range 8, ∑ v ∈ range (8 * m), jump W p (v / m) k *
        (trap d (x k p v) - trap d (x k p v - m)) +
      ∑ k ∈ range 9, ∑ p ∈ range 8, ∑ v ∈ range (8 * m), jump W p (v / m) k *
        ((Sq (x k p v) - Sq (x k p (v + 1))) / d) := by
    rw [← sum_blocks m (fun v => ∑ k ∈ range 9, ∑ p ∈ range 8, jump W p (v / m) k *
        ((trap d (x k p v) - trap d (x k p v - m)) + (Sq (x k p v) - Sq (x k p (v + 1))) / d)),
      sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    ring
  rw [r2, harea]
  linarith

end Cube
