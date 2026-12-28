import PlanesThroughCube.Ladder
import PlanesThroughCube.Tilt

/-!
# The weight that one plane `a x + b y + z = T` with `0 < a ≤ b ≤ 1` can get
-/
open Finset
namespace Cube

section
variable (t : Table) (m : ℕ) (a b c T : ℝ)

/-- Third difference of the squares at the corners of a block. -/
noncomputable def third (p q r : ℕ) : ℝ :=
  (zz m a b c T p q r - zz m a b c T (p + 1) q r - zz m a b c T p (q + 1) r + zz m a b c T (p + 1) (q + 1) r)
  - (zz m a b c T p q (r + 1) - zz m a b c T (p + 1) q (r + 1) - zz m a b c T p (q + 1) (r + 1)
      + zz m a b c T (p + 1) (q + 1) (r + 1))

noncomputable def A3 : ℝ := ∑ p ∈ range t.M, ∑ q ∈ range t.M, ∑ r ∈ range t.M, t.W p q r * third m a b c T p q r
end

variable {t : Table} {m : ℕ} {a b c T : ℝ}

theorem Ar_eq : Ar t.M t.W m a b c T = A3 t m a b c T := by
  unfold Ar A3
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  exact (abel (fun r => t.W p q r) (fun r => zz m a b c T p q r - zz m a b c T (p + 1) q r -
    zz m a b c T p (q + 1) r + zz m a b c T (p + 1) (q + 1) r)
    (W_out t (by omega))).symm

theorem A3_12 : A3 t m a b c T = A3 t m b a c T := by
  unfold A3
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  have h : ∀ x y z : ℕ, zz m a b c T x y z = zz m b a c T y x z := by
    intro x y z; unfold zz; congr 1; ring
  rw [W12 t]; congr 1; unfold third; simp only [h]; ring

theorem A3_23 : A3 t m a b c T = A3 t m a c b T := by
  unfold A3
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  have h : ∀ x y z : ℕ, zz m a b c T x y z = zz m a c b T x z y := by
    intro x y z; unfold zz; congr 1; ring
  rw [W23 t]; congr 1; unfold third; simp only [h]; ring

/-- The closed formula is the sum that the box search bounds. -/
theorem Ar_NN (hm : 0 < m) (ha : 0 < a) : Ar t.M t.W m b a 1 T = m ^ 2 * a * NN t a b (T / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz : ∀ p q k : ℕ, zz m b a 1 T p q k = m ^ 2 * sq (T / m - q * a - p * b - k) := by
    intro p q k
    unfold zz
    rw [← sq_mul _ hm']; congr 1; field_simp; ring
  unfold Ar NN Nk
  rw [sum_comm, sum_comm (s := range (t.M + 1)) (t := range t.M), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h := abel (fun p => jump t.W p i k) (fun p => zz m b a 1 T p i k - zz m b a 1 T p (i + 1) k)
    (jump_out i k)
  calc _ = ∑ p ∈ range t.M, jump t.W p i k * (zz m b a 1 T p i k - zz m b a 1 T p (i + 1) k -
        (zz m b a 1 T (p + 1) i k - zz m b a 1 T (p + 1) (i + 1) k)) :=
        sum_congr rfl fun p _ => by ring
    _ = _ := h
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have e : (jump t.W j i k - if j = 0 then 0 else jump t.W (j - 1) i k) = t.dd i j k := (dd_eq i j k).symm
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
noncomputable def cutw (t : Table) (m : ℕ) (a b T : ℝ) : ℝ :=
  ∑ i ∈ range (t.M * m), ∑ j ∈ range (t.M * m), ∑ k ∈ range (t.M * m), t.W (i / m) (j / m) (k / m) *
    ind (0 < T - a * i - b * j - k ∧ T - a * i - b * j - k < 1 + a + b)

/-- Twice the largest weight for one plane. -/
noncomputable def lim (t : Table) (num E Z m : ℕ) : ℝ :=
  m ^ 2 * (20000 * t.total / (t.M * num)) + (m - 1) * E + Z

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
theorem Sz (e₁ e₂ : ℝ) : S t.M t.W m b a 1 T e₁ e₂ = ∑ i ∈ range (t.M * m), ∑ j ∈ range (t.M * m), ∑ k ∈ range (t.M * m),
    t.W (i / m) (j / m) (k / m) *
      ind (e₁ * b + e₂ * a < T - a * i - b * j - k ∧ T - a * i - b * j - k ≤ e₁ * b + e₂ * a + 1) := by
  unfold S
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [W12 t]; congr 1; apply ind_congr
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem Sx (e₁ e₂ : ℝ) : S t.M t.W m 1 b a T e₁ e₂ = ∑ i ∈ range (t.M * m), ∑ j ∈ range (t.M * m), ∑ k ∈ range (t.M * m),
    t.W (i / m) (j / m) (k / m) *
      ind (e₁ + e₂ * b < T - a * i - b * j - k ∧ T - a * i - b * j - k ≤ e₁ + e₂ * b + a) := by
  unfold S
  rw [sum_rev]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [W23 t (k / m), W12 t (k / m), W23 t (i / m)]; congr 1; apply ind_congr
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem Sy (e₁ e₂ : ℝ) : S t.M t.W m 1 a b T e₁ e₂ = ∑ i ∈ range (t.M * m), ∑ j ∈ range (t.M * m), ∑ k ∈ range (t.M * m),
    t.W (i / m) (j / m) (k / m) *
      ind (e₁ + e₂ * a < T - a * i - b * j - k ∧ T - a * i - b * j - k ≤ e₁ + e₂ * a + b) := by
  unfold S
  rw [sum_rot]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [W12 t (k / m), W23 t (i / m)]; congr 1; apply ind_congr
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- The counting argument with our tables of error terms. -/
theorem core_W (hm : 0 < m) {c₁ c₂ : ℝ} (hc : 0 < c) (h2 : 0 < c₂) (h21 : c₂ ≤ c₁) {K : ℕ → ℕ}
    (hK : ∀ j, (∀ y : ℝ, ∑ k ∈ range (t.M + 1), ins t.M (fun p => (t.k1 j k p : ℝ)) (colm m (En m c₁ c₂ c T k y)) ≤ K j) ∧
      ∀ y : ℝ, ∑ k ∈ range (t.M + 1), ins t.M (fun p => (t.k2 j k p : ℝ)) (colm m (En m c₁ c₂ c T k y)) ≤ K j)
    {s : ℕ} (hs : Bound t.M t.aj (c / c₁) s) {e e' : ℝ} (he : (e = 0 ∧ e' = 1) ∨ (e = 1 ∧ e' = 0)) :
    S t.M t.W m c₁ c₂ c T e 0 + S t.M t.W m c₁ c₂ c T e' 1 ≤ Ar t.M t.W m c₁ c₂ c T / (c₁ * c₂)
      + ∑ j ∈ range (t.M + 1), (K j : ℝ) + 1 / 4 * t.hSum + (m - 1) * s := by
  obtain ⟨R, hR, hRs⟩ := hs
  have h1 : 0 < c₁ := h2.trans_le h21
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have := core (M := t.M) (W := t.W) (T := T) (K := fun j => (K j : ℝ)) (R := fun q => (R q : ℝ))
    (H := fun i k => (t.hh i k : ℝ)) hm
    (fun p q => W_out t (by omega)) (fun p k => W_out t (by omega)) (fun q k => W_out t (by omega)) hc h2 h21
    (fun i k => Nat.cast_nonneg _) (fun i _ q hq k _ => hh_ok t i q k hq) he
    (by
      intro j _ y
      rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have e1 : ∀ k, kk t.W 0 j k = fun p => (t.k1 j k p : ℝ) := fun k => funext fun p => kk_zero t j k p
        simp only [e1]; exact (hK j).1 y
      · have e1 : ∀ k, kk t.W 1 j k = fun p => (t.k2 j k p : ℝ) := fun k => funext fun p => kk_one t j k p
        simp only [e1]; exact (hK j).2 y)
    (by
      intro q hq y
      have := hR q hq (En m c₁ c₂ c T 0 y / m)
      have e1 : ∀ k : ℕ, colm m (En m c₁ c₂ c T k y) = ⌈En m c₁ c₂ c T 0 y / m - k * (c / c₁)⌉ - 1 := by
        intro k; unfold colm; rw [En_div hm h1 k y]
      simp only [aj_W, e1]
      exact this)
  refine this.trans ?_
  have hR' : ∑ q ∈ range t.M, (R q : ℝ) ≤ s := by exact_mod_cast hRs
  have hH : ∑ i ∈ range (t.M + 1), ∑ k ∈ range (t.M + 1), (t.hh i k : ℝ) = t.hSum := by
    unfold Table.hSum; simp only [sumTo_eq]; push_cast; rfl
  rw [hH]
  have := mul_le_mul_of_nonneg_left hR' (sub_nonneg.2 m1)
  linarith

/-- One plane: twice its weight is at most `lim m`. -/
theorem one_plane {num E Z : ℕ} (hrun : t.search num = true) (hr : t.rounding E Z = true) (hM : 0 < t.M)
    (hnum : 0 < num) (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (T : ℝ)
    (hT2 : 2 * T ≤ t.M * m * (1 + a + b)) : 2 * cutw t m a b T ≤ lim t num E Z m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : 0 < b := ha.trans_le hab
  by_cases hT : 0 ≤ T ∧ T ≤ t.M * m * (1 + a + b)
  · -- the main case
    obtain ⟨hF, hZ⟩ := rounding_ok t hr
    obtain ⟨s₁, s₂, s₃, b₁, b₂, b₃, hs⟩ := hF b a ha hab hb
    have z := core_W (t := t) (m := m) (T := T) (c := 1) (e := 0) (e' := 1) hm one_pos ha hab
      (K := fun j => max (fastMax t.M (t.k1 j)) (fastMax t.M (t.k2 j)))
      (fun j => ⟨fun y => (fastMax_ok _ _ _ fun k => fast_step hm hb0 hb y k).trans (by push_cast; exact le_max_left _ _),
        fun y => (fastMax_ok _ _ _ fun k => fast_step hm hb0 hb y k).trans (by push_cast; exact le_max_right _ _)⟩)
      b₁ (Or.inl ⟨rfl, rfl⟩)
    have x := core_W (t := t) (m := m) (T := T) (c := a) (e := 1) (e' := 0) hm ha hb0 hb
      (K := fun j => max (slowMax t.M (t.k1 j)) (slowMax t.M (t.k2 j)))
      (fun j => ⟨fun y => (slowMax_ok _ _ _ fun k => slow_step hm one_pos ha (hab.trans hb) y k).trans
          (by push_cast; exact le_max_left _ _),
        fun y => (slowMax_ok _ _ _ fun k => slow_step hm one_pos ha (hab.trans hb) y k).trans
          (by push_cast; exact le_max_right _ _)⟩)
      (by rw [div_one]; exact b₃) (Or.inr ⟨rfl, rfl⟩)
    have y := core_W (t := t) (m := m) (T := T) (c := b) (e := 0) (e' := 1) hm hb0 ha (hab.trans hb)
      (K := fun j => max (slowMax t.M (t.k1 j)) (slowMax t.M (t.k2 j)))
      (fun j => ⟨fun y => (slowMax_ok _ _ _ fun k => slow_step hm one_pos hb0 hb y k).trans
          (by push_cast; exact le_max_left _ _),
        fun y => (slowMax_ok _ _ _ fun k => slow_step hm one_pos hb0 hb y k).trans
          (by push_cast; exact le_max_right _ _)⟩)
      (by rw [div_one]; exact b₂) (Or.inl ⟨rfl, rfl⟩)
    have k1 : ∑ j ∈ range (t.M + 1), ((max (fastMax t.M (t.k1 j)) (fastMax t.M (t.k2 j)) : ℕ) : ℝ) = t.kFast := by
      unfold Table.kFast; rw [sumTo_eq]; push_cast; rfl
    have k2 : ∑ j ∈ range (t.M + 1), ((max (slowMax t.M (t.k1 j)) (slowMax t.M (t.k2 j)) : ℕ) : ℝ) = t.kSlow := by
      unfold Table.kSlow; rw [sumTo_eq]; push_cast; rfl
    rw [k1] at z
    rw [k2] at x y
    have c1 : cutw t m a b T ≤ S t.M t.W m b a 1 T 0 0 + S t.M t.W m 1 b a T 1 0 + S t.M t.W m 1 a b T 1 1 := by
      rw [Sz, Sx, Sy]; unfold cutw
      simp only [← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      have := cut_split1 (a := a) (b := b) _ (T - a * i - b * j - k) (W_nonneg t (i / m) (j / m) (k / m))
      simpa only [zero_mul, one_mul, zero_add, add_zero] using this
    have c2 : cutw t m a b T ≤ S t.M t.W m b a 1 T 1 1 + S t.M t.W m 1 b a T 0 1 + S t.M t.W m 1 a b T 0 0 := by
      rw [Sz, Sx, Sy]; unfold cutw
      simp only [← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      have := cut_split2 (a := a) (b := b) _ (T - a * i - b * j - k) (W_nonneg t (i / m) (j / m) (k / m))
      simp only [zero_mul, one_mul, zero_add, add_zero]
      rw [show b + a = a + b by ring, show a + b + 1 = 1 + a + b by ring]
      exact this
    have e1 : Ar t.M t.W m 1 b a T = Ar t.M t.W m b a 1 T := by
      rw [Ar_eq, Ar_eq, A3_12, A3_23]
    have e2 : Ar t.M t.W m 1 a b T = Ar t.M t.W m b a 1 T := by
      rw [Ar_eq, Ar_eq, A3_12, A3_23, A3_12]
    rw [e1] at x
    rw [e2] at y
    have area : Ar t.M t.W m b a 1 T / (b * a) + Ar t.M t.W m b a 1 T / (1 * b) + Ar t.M t.W m b a 1 T / (1 * a) ≤
        m ^ 2 * (20000 * t.total / (t.M * num)) := by
      have i := ineq hrun hM (s := T / m) ha hab hb (div_nonneg hT.1 hm'.le)
        (by rw [div_le_iff₀ hm']; linarith [hT.2]) (Or.inl (by rw [← mul_div_assoc, div_le_iff₀ hm']; linarith))
      rw [Ar_NN hm ha]
      have : m ^ 2 * a * NN t a b (T / m) / (b * a) + m ^ 2 * a * NN t a b (T / m) / (1 * b) +
          m ^ 2 * a * NN t a b (T / m) / (1 * a) = m ^ 2 * ((1 + a + b) * NN t a b (T / m) / b) := by
        field_simp
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hMn : (0 : ℝ) < t.M * num := by positivity
      rw [div_le_div_iff₀ hb0 hMn]; linarith
    unfold lim
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hs' : (s₁ : ℝ) + s₂ + s₃ ≤ E := by exact_mod_cast hs
    have hZ' : 4 * ((t.kFast : ℝ) + 2 * t.kSlow) + 3 * t.hSum ≤ 4 * Z := by exact_mod_cast hZ
    have := mul_le_mul_of_nonneg_left hs' (sub_nonneg.2 m1)
    linarith
  · -- no cell is cut
    have h0 : cutw t m a b T = 0 := by
      unfold cutw
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
      rw [ind_false, mul_zero]
      rintro ⟨h1, h2⟩
      apply hT
      have i1 : (i : ℝ) + 1 ≤ t.M * m := by exact_mod_cast mem_range.1 hi
      have j1 : (j : ℝ) + 1 ≤ t.M * m := by exact_mod_cast mem_range.1 hj
      have k1 : (k : ℝ) + 1 ≤ t.M * m := by exact_mod_cast mem_range.1 hk
      have i2 : (0 : ℝ) ≤ a * i := mul_nonneg ha.le (Nat.cast_nonneg _)
      have j2 : (0 : ℝ) ≤ b * j := mul_nonneg hb0.le (Nat.cast_nonneg _)
      have k2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have i3 := mul_le_mul_of_nonneg_left i1 ha.le
      have j3 := mul_le_mul_of_nonneg_left j1 hb0.le
      constructor <;> linarith
    rw [h0]
    unfold lim
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_nonneg (sub_nonneg.2 m1) (Nat.cast_nonneg (α := ℝ) E)
    have : (0 : ℝ) ≤ m ^ 2 * (20000 * t.total / (t.M * num)) := by positivity
    have : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
    linarith

end Cube
