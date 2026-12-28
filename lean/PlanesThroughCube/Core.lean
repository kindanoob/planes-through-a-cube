import PlanesThroughCube.Count

open Finset
namespace Cube

section
variable (M : ℕ) (W : ℕ → ℕ → ℕ → ℝ) (m : ℕ) (c₁ c₂ c T : ℝ)

/-- The weight of the cells `(u,v,k)` with `c k < T - c₁ (u+e₁) - c₂ (v+e₂) ≤ c (k+1)`. -/
noncomputable def S (e₁ e₂ : ℝ) : ℝ :=
  ∑ u ∈ range (M * m), ∑ v ∈ range (M * m), ∑ k ∈ range (M * m), W (u / m) (v / m) (k / m) *
    ind (c * k < T - c₁ * (u + e₁) - c₂ * (v + e₂) ∧ T - c₁ * (u + e₁) - c₂ * (v + e₂) ≤ c * (k + 1))

/-- The end of the half-plane under the wall `k` at the height `y`. -/
noncomputable def En (k : ℕ) (y : ℝ) : ℝ := (T - c * (k * m) - c₂ * y) / c₁

/-- The squares that give the integral of the weight over the plane. -/
noncomputable def zz (p q k : ℕ) : ℝ := sq (T - m * (c₁ * p + c₂ * q + c * k))

noncomputable def Ar : ℝ := ∑ p ∈ range M, ∑ q ∈ range M, ∑ k ∈ range (M + 1), jump W p q k *
  (zz m c₁ c₂ c T p q k - zz m c₁ c₂ c T (p + 1) q k - zz m c₁ c₂ c T p (q + 1) k
    + zz m c₁ c₂ c T (p + 1) (q + 1) k)
end

variable {M : ℕ} {W : ℕ → ℕ → ℕ → ℝ} {m : ℕ} {c₁ c₂ c T : ℝ}

theorem S_eq (h8 : ∀ p q, W p q M = 0) (hc : 0 < c) (h1 : 0 < c₁) (e₁ e₂ : ℝ) :
    S M W m c₁ c₂ c T e₁ e₂ = ∑ q ∈ range M, ∑ s ∈ range m, ∑ k ∈ range (M + 1), ∑ p ∈ range M,
      jump W p q k * cnt m e₁ (En m c₁ c₂ c T k ((q * m + s : ℕ) + e₂) - p * m) := by
  unfold S
  have a : ∀ u v : ℕ, ∑ k ∈ range (M * m), W (u / m) (v / m) (k / m) *
      ind (c * k < T - c₁ * (u + e₁) - c₂ * (v + e₂) ∧ T - c₁ * (u + e₁) - c₂ * (v + e₂) ≤ c * (k + 1))
      = ∑ k ∈ range (M + 1), jump W (u / m) (v / m) k *
        ind (c * (k * m) < T - c₁ * (u + e₁) - c₂ * (v + e₂)) :=
    fun u v => column (fun k => W (u / m) (v / m) k) (h8 _ _) hc _
  simp only [a]
  rw [sum_comm, sum_blocks m (fun v => ∑ u ∈ range (M * m), ∑ k ∈ range (M + 1), jump W (u / m) (v / m) k *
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

/-- The value `v g` of the column `g`, and `0` outside the cube. -/
noncomputable def ins (M : ℕ) (v : ℕ → ℝ) (g : ℤ) : ℝ := if 0 ≤ g ∧ g < M then v g.toNat else 0

theorem one_col (hm : 0 < m) (x : ℝ) {F : ℕ → ℝ → ℝ} {v : ℕ → ℝ}
    (h0 : ∀ p x, x ≤ 0 ∨ (m : ℝ) < x → F p x = 0) (h1 : ∀ p x, F p x ≤ v p) :
    ∑ p ∈ range M, F p (x - p * m) ≤ ins M v (colm m x) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ p : ℕ, (p : ℤ) ≠ colm m x → F p (x - p * m) = 0 := by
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
  unfold ins
  split_ifs with h
  · have hg : (((colm m x).toNat : ℕ) : ℤ) = colm m x := Int.toNat_of_nonneg h.1
    rw [sum_eq_single_of_mem (colm m x).toNat (by rw [mem_range]; omega)]
    · exact h1 _ _
    · intro p _ hp
      exact key p (by intro hh; apply hp; omega)
  · rw [sum_eq_zero]
    intro p hp
    rw [mem_range] at hp
    exact key p (by intro hh; apply h; omega)

theorem rho_diff (m : ℕ) (x : ℝ) : rho m 0 x - rho m 1 x ≤ 1 := by
  unfold rho
  rw [cnt_one]
  have h1 := ind_nonneg ((m : ℝ) < x)
  have h2 : ind (0 < x) ≤ 1 := by unfold ind; split_ifs <;> norm_num
  linarith

/-- The jump in the row before `j`. -/
def pjump (W : ℕ → ℕ → ℕ → ℝ) (p j k : ℕ) : ℝ := if j = 0 then 0 else jump W p (j - 1) k

/-- The worst jumps at a height between two rows. -/
noncomputable def kk (W : ℕ → ℕ → ℕ → ℝ) (e : ℝ) (j k p : ℕ) : ℝ :=
  if e = 0 then max (max (jump W p j k) (-pjump W p j k)) 0 else max (max (-jump W p j k) (pjump W p j k)) 0

set_option maxHeartbeats 1000000 in
/-- Lemma 1 of the written proof for one kind of corner, both directions added. -/
theorem core (hm : 0 < m) (h8 : ∀ p q, W p q M = 0) (h8' : ∀ p k, W p M k = 0) (h8'' : ∀ q k, W M q k = 0)
    (hc : 0 < c) (h2 : 0 < c₂) (h21 : c₂ ≤ c₁)
    {K R : ℕ → ℝ} {H : ℕ → ℕ → ℝ} (hH0 : ∀ i k, 0 ≤ H i k)
    (hH : ∀ i < M + 1, ∀ q < M, ∀ k < M + 1, jump W i q k - (if i = 0 then 0 else jump W (i - 1) q k) ≤ H i k)
    {e e' : ℝ} (he : (e = 0 ∧ e' = 1) ∨ (e = 1 ∧ e' = 0))
    (hK : ∀ j < M + 1, ∀ y : ℝ, ∑ k ∈ range (M + 1), ins M (kk W e j k) (colm m (En m c₁ c₂ c T k y)) ≤ K j)
    (hR : ∀ q < M, ∀ y : ℝ, ∑ k ∈ range (M + 1),
      ins M (fun p => |jump W p q k|) (colm m (En m c₁ c₂ c T k y)) ≤ R q) :
    S M W m c₁ c₂ c T e 0 + S M W m c₁ c₂ c T e' 1 ≤ Ar M W m c₁ c₂ c T / (c₁ * c₂)
      + ∑ j ∈ range (M + 1), K j + 1 / 4 * (∑ i ∈ range (M + 1), ∑ k ∈ range (M + 1), H i k)
      + (m - 1) * ∑ q ∈ range M, R q := by
  have h1 : 0 < c₁ := lt_of_lt_of_le h2 h21
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set d := c₂ / c₁ with hd
  have hd0 : 0 < d := div_pos h2 h1
  have hd1 : d ≤ 1 := (div_le_one h1).2 h21
  -- the ends go down by `d`
  have hE : ∀ (k : ℕ) (y t : ℝ), En m c₁ c₂ c T k (y + t) = En m c₁ c₂ c T k y - t * d := by
    intro k y t; unfold En; rw [hd]; field_simp; ring
  -- rounding
  let A : ℝ → ℕ → ℕ → ℝ := fun e q y => ∑ k ∈ range (M + 1), ∑ p ∈ range M,
    jump W p q k * rho m e (En m c₁ c₂ c T k y - p * m)
  have r0 : ∀ x, x ≤ 0 ∨ (m : ℝ) < x → rho m e x = 0 ∧ rho m e' x = 0 := by
    intro x hx
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rho_out m (Or.inl rfl) hx, rho_out m (Or.inr rfl) hx⟩
    · exact ⟨rho_out m (Or.inr rfl) hx, rho_out m (Or.inl rfl) hx⟩
  have hA2 : ∀ q < M, ∀ y, A e q y + A e' q y ≤ R q := by
    intro q hq y
    refine le_trans ?_ (hR q hq y)
    simp only [A, ← sum_add_distrib]
    refine sum_le_sum fun k _ => one_col (F := fun p x => jump W p q k * rho m e x + jump W p q k * rho m e' x)
      hm (En m c₁ c₂ c T k y) ?_ ?_
    · intro p x hx
      simp only [(r0 x hx).1, (r0 x hx).2, mul_zero, add_zero]
    · intro p x
      have a := rho_zero m x
      have b := rho_one m x
      have s : |rho m e x + rho m e' x| ≤ 1 := by
        rw [abs_le]
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
      rw [← mul_add]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) s
  have hA3 : ∀ j < M + 1, ∀ y, A e j y + (if j = 0 then 0 else A e' (j - 1) y) ≤ K j := by
    intro j hj y
    refine le_trans ?_ (hK j hj y)
    have : A e j y + (if j = 0 then 0 else A e' (j - 1) y) = ∑ k ∈ range (M + 1), ∑ p ∈ range M,
        (fun p x => jump W p j k * rho m e x + pjump W p j k * rho m e' x) p (En m c₁ c₂ c T k y - p * m) := by
      simp only [A, pjump]
      split_ifs with h
      · simp
      · simp only [← sum_add_distrib]
    rw [this]
    refine sum_le_sum fun k _ => one_col (M := M) (v := kk W e j k)
      (F := fun p x => jump W p j k * rho m e x + pjump W p j k * rho m e' x) hm (En m c₁ c₂ c T k y) ?_ ?_
    · intro p x hx
      simp only [(r0 x hx).1, (r0 x hx).2, mul_zero, add_zero]
    · intro p x
      have a := rho_zero m x
      have b := rho_one m x
      have cc := rho_diff m x
      unfold kk
      generalize jump W p j k = u
      generalize pjump W p j k = v
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_left rfl]
        have n0 : 0 ≤ max (max u (-v)) 0 := le_max_right _ _
        have n1 : u ≤ max (max u (-v)) 0 := (le_max_left _ _).trans (le_max_left _ _)
        have n2 : -v ≤ max (max u (-v)) 0 := (le_max_right _ _).trans (le_max_left _ _)
        generalize max (max u (-v)) 0 = z at *
        have := mul_le_mul_of_nonneg_right n1 a.1
        have := mul_le_mul_of_nonneg_right n2 (neg_nonneg.2 b.2)
        have := mul_le_mul_of_nonneg_left cc n0
        linarith
      · rw [ite_eq_right one_ne_zero]
        have n0 : 0 ≤ max (max (-u) v) 0 := le_max_right _ _
        have n1 : -u ≤ max (max (-u) v) 0 := (le_max_left _ _).trans (le_max_left _ _)
        have n2 : v ≤ max (max (-u) v) 0 := (le_max_right _ _).trans (le_max_left _ _)
        generalize max (max (-u) v) 0 = z at *
        have := mul_le_mul_of_nonneg_right n2 a.1
        have := mul_le_mul_of_nonneg_right n1 (neg_nonneg.2 b.2)
        have := mul_le_mul_of_nonneg_left cc n0
        linarith
  have hround : ∑ q ∈ range M, ∑ s ∈ range m, (A e q (q * m + s) + A e' q (q * m + s + 1)) ≤
      ∑ j ∈ range (M + 1), K j + (m - 1) * ∑ q ∈ range M, R q := by
    obtain ⟨L, rfl⟩ : ∃ L, m = L + 1 := ⟨m - 1, by omega⟩
    have e1 : ∀ q ∈ range M, ∑ s ∈ range (L + 1), (A e q (q * (L + 1) + s) + A e' q (q * (L + 1) + s + 1)) ≤
        (A e q (q * (L + 1)) + A e' q ((q + 1) * (L + 1))) + L * R q := by
      intro q hq
      rw [sum_add_distrib, sum_range_succ' (fun s => A e q (q * (L + 1) + s)),
        sum_range_succ (fun s => A e' q (q * (L + 1) + s + 1))]
      have a : ∑ s ∈ range L, A e q (q * (L + 1) + (s + 1)) +
          ∑ s ∈ range L, A e' q (q * (L + 1) + s + 1) ≤ L * R q := by
        rw [← sum_add_distrib]
        calc _ ≤ ∑ s ∈ range L, R q := sum_le_sum fun s _ => hA2 q (mem_range.1 hq) (q * (L + 1) + (s + 1))
          _ = L * R q := by simp
      rw [show (q + 1) * (L + 1) = q * (L + 1) + L + 1 by ring, add_zero]
      linarith
    have e2 : ∑ q ∈ range M, (A e q (q * (L + 1)) + A e' q ((q + 1) * (L + 1))) =
        ∑ j ∈ range (M + 1), (A e j (j * (L + 1)) + (if j = 0 then 0 else A e' (j - 1) (j * (L + 1)))) := by
      have z : ∀ y, A e M y = 0 := by
        intro y
        refine sum_eq_zero fun k _ => sum_eq_zero fun p _ => ?_
        unfold jump; simp [h8']
      rw [sum_add_distrib, sum_add_distrib, sum_range_succ (fun j => A e j (j * (L + 1))), z,
        sum_range_succ' (fun j => if j = 0 then 0 else A e' (j - 1) (j * (L + 1)))]
      simp
    have e3 := sum_le_sum e1
    rw [sum_add_distrib, e2, ← mul_sum] at e3
    have e4 := sum_le_sum (s := range (M + 1)) (fun j hj => hA3 j (mem_range.1 hj) (j * (L + 1)))
    push_cast
    linarith
  -- trapezoid
  let x : ℕ → ℕ → ℕ → ℝ := fun k p v => En m c₁ c₂ c T k v - p * m
  have htrap : ∑ k ∈ range (M + 1), ∑ p ∈ range M, ∑ v ∈ range (M * m), jump W p (v / m) k *
      (trap d (x k p v) - trap d (x k p v - m)) ≤
      1 / 4 * ∑ i ∈ range (M + 1), ∑ k ∈ range (M + 1), H i k := by
    rw [sum_comm (s := range (M + 1)) (t := range (M + 1)) (f := fun i k => H i k), mul_sum]
    refine sum_le_sum fun k hk => ?_
    have e1 : ∑ p ∈ range M, ∑ v ∈ range (M * m), jump W p (v / m) k *
        (trap d (x k p v) - trap d (x k p v - m)) = ∑ i ∈ range (M + 1), ∑ v ∈ range (M * m),
        (jump W i (v / m) k - (if i = 0 then 0 else jump W (i - 1) (v / m) k)) *
          trap d (En m c₁ c₂ c T k 0 - i * m - v * d) := by
      rw [sum_comm, sum_comm (s := range (M + 1)) (t := range (M * m))]
      refine sum_congr rfl fun v _ => ?_
      have hx : ∀ p : ℕ, x k p v = En m c₁ c₂ c T k 0 - p * m - v * d := by
        intro p
        have := hE k 0 v
        rw [zero_add] at this
        simp only [x, this]; ring
      rw [← abel (fun p => jump W p (v / m) k) (fun i : ℕ => trap d (En m c₁ c₂ c T k 0 - i * m - v * d))
        (by unfold jump; simp [h8''])]
      refine sum_congr rfl fun p _ => ?_
      rw [hx, show En m c₁ c₂ c T k 0 - p * m - v * d - m = En m c₁ c₂ c T k 0 - ((p + 1 : ℕ) : ℝ) * m - v * d by
        push_cast; ring]
    rw [e1, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hv : ∀ v < M * m, v / m < M := fun v hv => Nat.div_lt_of_lt_mul (by linarith)
    have a := one_hit (N := M * m) (E := En m c₁ c₂ c T k 0 - i * m) (φ := trap d)
      (g := fun v => jump W i (v / m) k - (if i = 0 then 0 else jump W (i - 1) (v / m) k)) hd0 (by norm_num)
      (hH0 i k) (fun y hy => trap_out hd0 hy)
      (trap_in hd0 hd1) (fun v h => hH i (mem_range.1 hi) _ (hv v h) k (mem_range.1 hk))
    linarith
  -- area
  let Sq : ℝ → ℝ := fun y => sq y - sq (y - m)
  have harea : ∑ k ∈ range (M + 1), ∑ p ∈ range M, ∑ v ∈ range (M * m), jump W p (v / m) k *
      ((Sq (x k p v) - Sq (x k p (v + 1))) / d) = Ar M W m c₁ c₂ c T / (c₁ * c₂) := by
    unfold Ar
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm (s := range M) (t := range (M + 1)), sum_div]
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
  have split : ∀ q ∈ range M, (∑ s ∈ range m, ∑ k ∈ range (M + 1), ∑ p ∈ range M,
        jump W p q k * cnt m e (En m c₁ c₂ c T k ((q * m + s : ℕ) + 0) - p * m)) +
      (∑ s ∈ range m, ∑ k ∈ range (M + 1), ∑ p ∈ range M,
        jump W p q k * cnt m e' (En m c₁ c₂ c T k ((q * m + s : ℕ) + 1) - p * m)) =
      ∑ s ∈ range m, (A e q (q * m + s) + A e' q (q * m + s + 1)) +
      ∑ s ∈ range m, ∑ k ∈ range (M + 1), ∑ p ∈ range M, jump W p ((q * m + s) / m) k *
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
  have r2 : ∑ q ∈ range M, ∑ s ∈ range m, ∑ k ∈ range (M + 1), ∑ p ∈ range M, jump W p ((q * m + s) / m) k *
        ((trap d (x k p (q * m + s)) - trap d (x k p (q * m + s) - m)) +
          (Sq (x k p (q * m + s)) - Sq (x k p (q * m + s + 1))) / d) =
      ∑ k ∈ range (M + 1), ∑ p ∈ range M, ∑ v ∈ range (M * m), jump W p (v / m) k *
        (trap d (x k p v) - trap d (x k p v - m)) +
      ∑ k ∈ range (M + 1), ∑ p ∈ range M, ∑ v ∈ range (M * m), jump W p (v / m) k *
        ((Sq (x k p v) - Sq (x k p (v + 1))) / d) := by
    rw [← sum_blocks m (fun v => ∑ k ∈ range (M + 1), ∑ p ∈ range M, jump W p (v / m) k *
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
