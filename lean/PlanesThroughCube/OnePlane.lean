import PlanesThroughCube.Ladder
import PlanesThroughCube.Tilt

/-!
# The weight that one plane `a x + b y + z = T` with `0 < a ≤ b ≤ 1` can get
-/
open Finset
namespace Cube

section
variable (m : ℕ) (a b c T : ℝ)

/-- Third difference of the squares at the corners of a block. -/
noncomputable def third (p q r : ℕ) : ℝ :=
  (zz m a b c T p q r - zz m a b c T (p + 1) q r - zz m a b c T p (q + 1) r + zz m a b c T (p + 1) (q + 1) r)
  - (zz m a b c T p q (r + 1) - zz m a b c T (p + 1) q (r + 1) - zz m a b c T p (q + 1) (r + 1)
      + zz m a b c T (p + 1) (q + 1) (r + 1))

noncomputable def A3 : ℝ := ∑ p ∈ range 8, ∑ q ∈ range 8, ∑ r ∈ range 8, WR p q r * third m a b c T p q r
end

variable {m : ℕ} {a b c T : ℝ}

theorem WR12 (i j k : ℕ) : WR i j k = WR j i k := by unfold WR; rw [w_sym12]
theorem WR23 (i j k : ℕ) : WR i j k = WR i k j := by unfold WR; rw [w_sym23]
theorem WR_nonneg (i j k : ℕ) : 0 ≤ WR i j k := by unfold WR; exact_mod_cast w_nonneg i j k

theorem Ar_eq : Ar WR m a b c T = A3 m a b c T := by
  unfold Ar A3
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  exact (abel (fun r => WR p q r) (fun r => zz m a b c T p q r - zz m a b c T (p + 1) q r -
    zz m a b c T p (q + 1) r + zz m a b c T (p + 1) (q + 1) r)
    (by unfold WR; rw [w_out (by omega), Int.cast_zero])).symm

theorem A3_12 : A3 m a b c T = A3 m b a c T := by
  unfold A3
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  have h : ∀ x y z : ℕ, zz m a b c T x y z = zz m b a c T y x z := by
    intro x y z; unfold zz; congr 1; ring
  rw [WR12]; congr 1; unfold third; simp only [h]; ring

theorem A3_23 : A3 m a b c T = A3 m a c b T := by
  unfold A3
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  have h : ∀ x y z : ℕ, zz m a b c T x y z = zz m a c b T x z y := by
    intro x y z; unfold zz; congr 1; ring
  rw [WR23]; congr 1; unfold third; simp only [h]; ring

/-- The closed formula is the sum that the box search bounds. -/
theorem Ar_NN (hm : 0 < m) (ha : 0 < a) : Ar WR m b a 1 T = m ^ 2 * a * NN a b (T / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz : ∀ p q k : ℕ, zz m b a 1 T p q k = m ^ 2 * sq (T / m - q * a - p * b - k) := by
    intro p q k
    unfold zz
    rw [← sq_mul _ hm']; congr 1; field_simp; ring
  unfold Ar NN Nk
  rw [sum_comm, sum_comm (s := range 9) (t := range 8), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h := abel (fun p => jump WR p i k) (fun p => zz m b a 1 T p i k - zz m b a 1 T p (i + 1) k)
    (by rw [jump_WR]; unfold jumpZ; rw [w_out (by omega), w_out (by omega)]; simp)
  calc _ = ∑ p ∈ range 8, jump WR p i k * (zz m b a 1 T p i k - zz m b a 1 T p (i + 1) k -
        (zz m b a 1 T (p + 1) i k - zz m b a 1 T (p + 1) (i + 1) k)) :=
        sum_congr rfl fun p _ => by ring
    _ = _ := h
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have e : (jump WR j i k - if j = 0 then 0 else jump WR (j - 1) i k) = (dd i j k : ℝ) := by
          unfold dd; rw [jump_WR, jump_WR]; split_ifs <;> push_cast <;> rfl
        rw [e, hz, hz]
        unfold psi
        rw [show T / m - ((i + 1 : ℕ) : ℝ) * a - j * b - k = T / m - i * a - j * b - k - a by push_cast; ring]
        field_simp

theorem sum_rev (N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ∑ k ∈ range N, ∑ j ∈ range N, ∑ i ∈ range N, F k j i =
    ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, F k j i := by
  rw [sum_comm, sum_congr rfl fun j _ => sum_comm, sum_comm]

theorem sum_rot (N : ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ∑ k ∈ range N, ∑ i ∈ range N, ∑ j ∈ range N, F k i j =
    ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, F k i j := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- The weight of the cells that the plane `a x + b y + z = T` cuts. -/
noncomputable def cutw (m : ℕ) (a b T : ℝ) : ℝ :=
  ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m), WR (i / m) (j / m) (k / m) *
    ind (0 < T - a * i - b * j - k ∧ T - a * i - b * j - k < 1 + a + b)

/-- Twice the largest weight for one plane. -/
noncomputable def lim (m : ℕ) : ℝ := m ^ 2 * (100 * 313375792 / 233)
  + 15 / 4 * (∑ q ∈ range 8, ∑ k ∈ range 9, ((up q k : ℝ) + down q k))
  + (m - 1) * (∑ q ∈ range 8, (fastMax q : ℝ) + 2 * ∑ q ∈ range 8, (slowMax q : ℝ))

theorem cut_split1 (p : ℝ) (x : ℝ) (hp : 0 ≤ p) :
    p * ind (0 < x ∧ x < 1 + a + b) ≤
      p * ind (0 < x ∧ x ≤ 1) + p * ind (1 < x ∧ x ≤ 1 + a) + p * ind (1 + a < x ∧ x ≤ 1 + a + b) := by
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have n1 := ind_nonneg (0 < x ∧ x ≤ 1)
  have n2 := ind_nonneg (1 < x ∧ x ≤ 1 + a)
  have n3 := ind_nonneg (1 + a < x ∧ x ≤ 1 + a + b)
  by_cases h : 0 < x ∧ x < 1 + a + b
  · rw [ind_true h]
    rcases le_or_gt x 1 with h1 | h1
    · rw [ind_true (p := 0 < x ∧ x ≤ 1) ⟨h.1, h1⟩]; linarith
    · rcases le_or_gt x (1 + a) with h2 | h2
      · rw [ind_true (p := 1 < x ∧ x ≤ 1 + a) ⟨h1, h2⟩]; linarith
      · rw [ind_true (p := 1 + a < x ∧ x ≤ 1 + a + b) ⟨h2, h.2.le⟩]; linarith
  · rw [ind_false h]; linarith

theorem cut_split2 (p : ℝ) (x : ℝ) (hp : 0 ≤ p) :
    p * ind (0 < x ∧ x < 1 + a + b) ≤
      p * ind (a + b < x ∧ x ≤ 1 + a + b) + p * ind (b < x ∧ x ≤ a + b) + p * ind (0 < x ∧ x ≤ b) := by
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have n1 := ind_nonneg (a + b < x ∧ x ≤ 1 + a + b)
  have n2 := ind_nonneg (b < x ∧ x ≤ a + b)
  have n3 := ind_nonneg (0 < x ∧ x ≤ b)
  by_cases h : 0 < x ∧ x < 1 + a + b
  · rw [ind_true h]
    rcases le_or_gt x b with h1 | h1
    · rw [ind_true (p := 0 < x ∧ x ≤ b) ⟨h.1, h1⟩]; linarith
    · rcases le_or_gt x (a + b) with h2 | h2
      · rw [ind_true (p := b < x ∧ x ≤ a + b) ⟨h1, h2⟩]; linarith
      · rw [ind_true (p := a + b < x ∧ x ≤ 1 + a + b) ⟨h2, h.2.le⟩]; linarith
  · rw [ind_false h]; linarith

/-- The three kinds of corners, each written as a sum over the cells `(i,j,k)`. -/
theorem Sz (e₁ e₂ : ℝ) : S WR m b a 1 T e₁ e₂ = ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m),
    WR (i / m) (j / m) (k / m) *
      ind (e₁ * b + e₂ * a < T - a * i - b * j - k ∧ T - a * i - b * j - k ≤ e₁ * b + e₂ * a + 1) := by
  unfold S
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [WR12]; congr 1; apply ind_congr
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem Sx (e₁ e₂ : ℝ) : S WR m 1 b a T e₁ e₂ = ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m),
    WR (i / m) (j / m) (k / m) *
      ind (e₁ + e₂ * b < T - a * i - b * j - k ∧ T - a * i - b * j - k ≤ e₁ + e₂ * b + a) := by
  unfold S
  rw [sum_rev]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [WR23 (k / m), WR12 (k / m), WR23 (i / m)]; congr 1; apply ind_congr
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem Sy (e₁ e₂ : ℝ) : S WR m 1 a b T e₁ e₂ = ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m),
    WR (i / m) (j / m) (k / m) *
      ind (e₁ + e₂ * a < T - a * i - b * j - k ∧ T - a * i - b * j - k ≤ e₁ + e₂ * a + b) := by
  unfold S
  rw [sum_rot]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [WR12 (k / m), WR23 (i / m)]; congr 1; apply ind_congr
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- One plane: twice its weight is at most `lim m`. -/
theorem one_plane (hrun : runAll () = true) (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (T : ℝ) :
    2 * cutw m a b T ≤ lim m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : 0 < b := ha.trans_le hab
  by_cases hT : 0 ≤ T ∧ T ≤ 8 * m * (1 + a + b)
  · -- the main case
    have z := core_WR (m := m) (T := T) (c := 1) (e := 0) (e' := 1) hm one_pos ha hab
      (fun q hq y => fast_ok hm hb0 hb hq y) (Or.inl ⟨rfl, rfl⟩)
    have x := core_WR (m := m) (T := T) (c := a) (e := 1) (e' := 0) hm ha hb0 hb
      (fun q hq y => slow_ok hm one_pos ha (hab.trans hb) hq y) (Or.inr ⟨rfl, rfl⟩)
    have y := core_WR (m := m) (T := T) (c := b) (e := 0) (e' := 1) hm hb0 ha (hab.trans hb)
      (fun q hq y => slow_ok hm one_pos hb0 hb hq y) (Or.inl ⟨rfl, rfl⟩)
    have c1 : cutw m a b T ≤ S WR m b a 1 T 0 0 + S WR m 1 b a T 1 0 + S WR m 1 a b T 1 1 := by
      rw [Sz, Sx, Sy]; unfold cutw
      simp only [← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      have := cut_split1 (a := a) (b := b) _ (T - a * i - b * j - k) (WR_nonneg (i / m) (j / m) (k / m))
      simpa only [zero_mul, one_mul, zero_add, add_zero] using this
    have c2 : cutw m a b T ≤ S WR m b a 1 T 1 1 + S WR m 1 b a T 0 1 + S WR m 1 a b T 0 0 := by
      rw [Sz, Sx, Sy]; unfold cutw
      simp only [← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      have := cut_split2 (a := a) (b := b) _ (T - a * i - b * j - k) (WR_nonneg (i / m) (j / m) (k / m))
      simp only [zero_mul, one_mul, zero_add, add_zero]
      rw [show b + a = a + b by ring, show a + b + 1 = 1 + a + b by ring]
      exact this
    have e1 : Ar WR m 1 b a T = Ar WR m b a 1 T := by
      rw [Ar_eq, Ar_eq, A3_12, A3_23]
    have e2 : Ar WR m 1 a b T = Ar WR m b a 1 T := by
      rw [Ar_eq, Ar_eq, A3_12, A3_23, A3_12]
    rw [e1] at x
    rw [e2] at y
    have area : Ar WR m b a 1 T / (b * a) + Ar WR m b a 1 T / (1 * b) + Ar WR m b a 1 T / (1 * a) ≤
        m ^ 2 * (100 * 313375792 / 233) := by
      have i := ineq hrun (s := T / m) ha hab hb (div_nonneg hT.1 hm'.le)
        (by rw [div_le_iff₀ hm']; linarith [hT.2])
      rw [Ar_NN hm ha]
      have : m ^ 2 * a * NN a b (T / m) / (b * a) + m ^ 2 * a * NN a b (T / m) / (1 * b) +
          m ^ 2 * a * NN a b (T / m) / (1 * a) = m ^ 2 * ((1 + a + b) * NN a b (T / m) / b) := by
        field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hb0]; linarith
    unfold lim
    linarith
  · -- no cell is cut
    have h0 : cutw m a b T = 0 := by
      unfold cutw
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
      rw [ind_false, mul_zero]
      rintro ⟨h1, h2⟩
      apply hT
      have i1 : (i : ℝ) + 1 ≤ 8 * m := by exact_mod_cast mem_range.1 hi
      have j1 : (j : ℝ) + 1 ≤ 8 * m := by exact_mod_cast mem_range.1 hj
      have k1 : (k : ℝ) + 1 ≤ 8 * m := by exact_mod_cast mem_range.1 hk
      have i2 : (0 : ℝ) ≤ a * i := mul_nonneg ha.le (Nat.cast_nonneg _)
      have j2 : (0 : ℝ) ≤ b * j := mul_nonneg hb0.le (Nat.cast_nonneg _)
      have k2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have i3 := mul_le_mul_of_nonneg_left i1 ha.le
      have j3 := mul_le_mul_of_nonneg_left j1 hb0.le
      constructor <;> linarith
    rw [h0]
    unfold lim
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have p1 : (0 : ℝ) ≤ ∑ q ∈ range 8, ∑ k ∈ range 9, ((up q k : ℝ) + down q k) :=
      sum_nonneg fun q _ => sum_nonneg fun k _ =>
        add_nonneg (by exact_mod_cast up_nonneg q k) (by exact_mod_cast down_nonneg q k)
    have p2 : (0 : ℝ) ≤ ∑ q ∈ range 8, (fastMax q : ℝ) :=
      sum_nonneg fun q _ => by exact_mod_cast foldl_max_nonneg _ _ _ le_rfl
    have p3 : (0 : ℝ) ≤ ∑ q ∈ range 8, (slowMax q : ℝ) :=
      sum_nonneg fun q _ => by exact_mod_cast foldl_max_nonneg _ _ _ le_rfl
    have := mul_nonneg (sub_nonneg.2 m1) (add_nonneg p2 (mul_nonneg zero_le_two p3))
    nlinarith [sq_nonneg (m : ℝ)]

end Cube
