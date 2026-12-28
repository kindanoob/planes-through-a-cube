import PlanesThroughCube.Imports

/-!
# Counting: one kind of lowest corner

`core` compares a weighted number of cells with a closed formula for an integral. It is Lemma 1 of
`PROOF.md` for one kind of corner, with a simpler bound for the rounding.
-/
open Finset
namespace Cube

/-- `1` if the statement is true, otherwise `0`. -/
noncomputable def ind (p : Prop) : ℝ := open Classical in if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
theorem ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

/-- The square of the positive part. -/
noncomputable def sq (x : ℝ) : ℝ := (max x 0) ^ 2

theorem sq_pos {x : ℝ} (h : 0 ≤ x) : sq x = x ^ 2 := by simp [sq, max_eq_left h]
theorem sq_neg {x : ℝ} (h : x ≤ 0) : sq x = 0 := by simp [sq, max_eq_right h]

theorem sq_div (x : ℝ) {c : ℝ} (hc : 0 < c) : sq (x / c) = sq x / c ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [sq_pos h, sq_pos (div_nonneg h hc.le), div_pow]
  · rw [sq_neg h, sq_neg (div_nonpos_of_nonpos_of_nonneg h hc.le), zero_div]

theorem sq_mul (x : ℝ) {c : ℝ} (hc : 0 < c) : sq (c * x) = c ^ 2 * sq x := by
  rcases le_total 0 x with h | h
  · rw [sq_pos h, sq_pos (mul_nonneg hc.le h), mul_pow]
  · rw [sq_neg h, sq_neg (mul_nonpos_of_nonneg_of_nonpos hc.le h), mul_zero]

/-- The part of the half-line below `x` inside `[0,m]`. -/
noncomputable def cl (m : ℕ) (x : ℝ) : ℝ := max (min x m) 0

/-- The number of whole numbers `r < m` with `r + e < x`. -/
noncomputable def cnt (m : ℕ) (e x : ℝ) : ℝ := ∑ r ∈ range m, ind ((r : ℝ) + e < x)

theorem cnt_zero (m : ℕ) (x : ℝ) : (x ≤ 0 → cnt m 0 x = 0) ∧ ((m : ℝ) < x → cnt m 0 x = m) ∧
    (0 < x → x ≤ m → x ≤ cnt m 0 x ∧ cnt m 0 x ≤ x + 1) := by
  induction m with
  | zero => simp [cnt]; intro h1 h2; linarith
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs : cnt (m + 1) 0 x = cnt m 0 x + ind ((m : ℝ) + 0 < x) := sum_range_succ _ _
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hs]; push_cast
    refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · rw [h1 h, ind_false (by linarith)]; ring
    · rw [h2 (by linarith), ind_true (by linarith)]
    · rcases le_or_gt x m with hx | hx
      · rw [ind_false (by linarith)]; have := h3 h hx; constructor <;> linarith
      · rw [h2 hx, ind_true (by linarith)]; constructor <;> linarith

theorem cnt_one (m : ℕ) (x : ℝ) : cnt m 1 x = cnt m 0 x + ind ((m : ℝ) < x) - ind (0 < x) := by
  have h1 : cnt (m + 1) 0 x = cnt m 0 x + ind ((m : ℝ) + 0 < x) := sum_range_succ _ _
  have h2 : cnt (m + 1) 0 x = (∑ r ∈ range m, ind (((r + 1 : ℕ) : ℝ) + 0 < x)) +
      ind (((0 : ℕ) : ℝ) + 0 < x) := sum_range_succ' _ _
  simp only [add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h1 h2
  unfold cnt at *
  simp only [add_zero] at *
  linarith

/-- The rounding error. -/
noncomputable def rho (m : ℕ) (e x : ℝ) : ℝ := cnt m e x - cl m x

theorem rho_out (m : ℕ) {e x : ℝ} (he : e = 0 ∨ e = 1) (h : x ≤ 0 ∨ (m : ℝ) < x) : rho m e x = 0 := by
  obtain ⟨h1, h2, -⟩ := cnt_zero m x
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : cnt m e x = cnt m 0 x := by
    rcases he with rfl | rfl
    · rfl
    · rw [cnt_one]
      rcases h with h | h
      · rw [ind_false (by linarith), ind_false (by linarith)]; ring
      · rw [ind_true (by linarith), ind_true (by linarith)]; ring
  unfold rho cl
  rw [key]
  rcases h with h | h
  · rw [h1 h, max_eq_right ((min_le_left _ _).trans h)]; ring
  · rw [h2 h, min_eq_right h.le, max_eq_left hm]; ring

theorem rho_zero (m : ℕ) (x : ℝ) : 0 ≤ rho m 0 x ∧ rho m 0 x ≤ 1 := by
  by_cases h : x ≤ 0 ∨ (m : ℝ) < x
  · rw [rho_out m (Or.inl rfl) h]; norm_num
  · push Not at h
    have := (cnt_zero m x).2.2 h.1 h.2
    unfold rho cl
    rw [min_eq_left h.2, max_eq_left h.1.le]; constructor <;> linarith

theorem rho_one (m : ℕ) (x : ℝ) : -1 ≤ rho m 1 x ∧ rho m 1 x ≤ 0 := by
  by_cases h : x ≤ 0 ∨ (m : ℝ) < x
  · rw [rho_out m (Or.inr rfl) h]; norm_num
  · push Not at h
    have := (cnt_zero m x).2.2 h.1 h.2
    unfold rho cl
    rw [min_eq_left h.2, max_eq_left h.1.le, cnt_one, ind_false (by linarith), ind_true h.1]
    constructor <;> linarith

/-- At most one of the numbers `E - v d` lies in `(0,d]`. -/
theorem one_hit {N : ℕ} {d E C G : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hG : 0 ≤ G) {g : ℕ → ℝ} {φ : ℝ → ℝ}
    (h0 : ∀ x, x ≤ 0 ∨ d < x → φ x = 0) (h1 : ∀ x, 0 ≤ φ x ∧ φ x ≤ C) (hg : ∀ v < N, g v ≤ G) :
    ∑ v ∈ range N, g v * φ (E - v * d) ≤ G * C := by
  by_cases h : ∃ v ∈ range N, φ (E - v * d) ≠ 0
  · obtain ⟨v, hv, hne⟩ := h
    have in1 : ∀ u : ℕ, φ (E - u * d) ≠ 0 → 0 < E - u * d ∧ E - u * d ≤ d := by
      intro u hu
      by_contra hc
      apply hu; apply h0
      by_contra hc'; push Not at hc'; exact hc hc'
    rw [sum_eq_single_of_mem v hv]
    · have := h1 (E - v * d)
      calc g v * φ (E - v * d) ≤ G * φ (E - v * d) :=
            mul_le_mul_of_nonneg_right (hg v (mem_range.1 hv)) this.1
        _ ≤ G * C := mul_le_mul_of_nonneg_left this.2 hG
    · intro u _ huv
      by_cases hu : φ (E - u * d) = 0
      · rw [hu, mul_zero]
      · exfalso; apply huv
        have a1 := in1 u hu
        have a2 := in1 v hne
        have b1 : (u : ℝ) < v + 1 := by
          by_contra hh; push Not at hh
          have := mul_le_mul_of_nonneg_right hh hd.le
          linarith
        have b2 : (v : ℝ) < u + 1 := by
          by_contra hh; push Not at hh
          have := mul_le_mul_of_nonneg_right hh hd.le
          linarith
        have c1 : u < v + 1 := by exact_mod_cast b1
        have c2 : v < u + 1 := by exact_mod_cast b2
        omega
  · push Not at h
    rw [sum_eq_zero (fun v hv => by rw [h v hv, mul_zero])]
    exact mul_nonneg hG hC

/-- Trapezoid against area, for the positive part. -/
noncomputable def trap (d y : ℝ) : ℝ :=
  (max y 0 + max (y - d) 0) - (sq y - sq (y - d)) / d

theorem trap_out {d y : ℝ} (hd : 0 < d) (h : y ≤ 0 ∨ d < y) : trap d y = 0 := by
  unfold trap
  rcases h with h | h
  · rw [sq_neg h, sq_neg (by linarith), max_eq_right h, max_eq_right (by linarith)]; simp
  · rw [sq_pos (by linarith), sq_pos (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp; ring

theorem trap_in {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (y : ℝ) : 0 ≤ trap d y ∧ trap d y ≤ 1 / 4 := by
  by_cases h : y ≤ 0 ∨ d < y
  · rw [trap_out hd h]; norm_num
  · push Not at h
    unfold trap
    rw [sq_pos h.1.le, sq_neg (by linarith), max_eq_left h.1.le, max_eq_right (by linarith)]
    have e : y + 0 - (y ^ 2 - 0) / d = y * (d - y) / d := by field_simp; ring
    rw [e]
    constructor
    · exact div_nonneg (mul_nonneg h.1.le (by linarith)) hd.le
    · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg (d - 2 * y)]

theorem cl_eq (m : ℕ) (x : ℝ) : cl m x = max x 0 - max (x - m) 0 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold cl
  rcases le_total x m with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : x - m ≤ 0), sub_zero]
  · rw [min_eq_right h, max_eq_left hm, max_eq_left (by linarith : (0 : ℝ) ≤ x),
      max_eq_left (by linarith : (0 : ℝ) ≤ x - m)]; ring

theorem sum_blocks (m : ℕ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ u ∈ range (N * m), f u = ∑ b ∈ range N, ∑ r ∈ range m, f (b * m + r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem block_div {m b r : ℕ} (hr : r < m) : (b * m + r) / m = b := by
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

/-- The jump of `W` at the wall `k` in the last direction. -/
def jump (W : ℕ → ℕ → ℕ → ℝ) (p q k : ℕ) : ℝ := W p q k - if k = 0 then 0 else W p q (k - 1)

theorem abel {M : ℕ} (g z : ℕ → ℝ) (hM : g M = 0) :
    ∑ k ∈ range M, g k * (z k - z (k + 1)) =
      ∑ k ∈ range (M + 1), (g k - if k = 0 then 0 else g (k - 1)) * z k := by
  have : ∀ N, ∑ k ∈ range N, g k * (z k - z (k + 1)) + g N * z N =
      ∑ k ∈ range (N + 1), (g k - if k = 0 then 0 else g (k - 1)) * z k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ _ (N + 1), ← ih, sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      ring
  rw [← this M, hM]; ring

/-- Each column of cells holds one cell at the height of the plane. -/
theorem column {M m : ℕ} (g : ℕ → ℝ) (h8 : g M = 0) {c : ℝ} (hc : 0 < c) (X : ℝ) :
    ∑ k ∈ range (M * m), g (k / m) * ind (c * k < X ∧ X ≤ c * (k + 1)) =
      ∑ k ∈ range (M + 1), (g k - if k = 0 then 0 else g (k - 1)) * ind (c * (k * m) < X) := by
  rw [← abel g (fun k => ind (c * (k * m) < X)) h8, sum_blocks]
  refine sum_congr rfl fun b _ => ?_
  have e : ∀ r ∈ range m, g ((b * m + r) / m) *
      ind (c * ((b * m + r : ℕ) : ℝ) < X ∧ X ≤ c * (((b * m + r : ℕ) : ℝ) + 1)) =
      g b * (ind (c * ((b * m + r : ℕ) : ℝ) < X) - ind (c * ((b * m + (r + 1) : ℕ) : ℝ) < X)) := by
    intro r hr
    rw [block_div (mem_range.1 hr)]
    congr 1
    push_cast
    by_cases h1 : c * ((b : ℝ) * m + r) < X
    · by_cases h2 : X ≤ c * ((b : ℝ) * m + r + 1)
      · rw [ind_true ⟨h1, h2⟩, ind_true h1, ind_false (by rw [← add_assoc]; exact not_lt.2 h2)]; ring
      · rw [ind_false (fun h => h2 h.2), ind_true h1,
          ind_true (by rw [← add_assoc]; exact not_le.1 h2)]; ring
    · rw [ind_false (fun h => h1 h.1), ind_false h1, ind_false]; · ring
      intro h; apply h1; nlinarith
  rw [sum_congr rfl e, ← mul_sum, sum_range_sub' (fun r => ind (c * ((b * m + r : ℕ) : ℝ) < X))]
  push_cast
  congr 3 <;> ring_nf

end Cube
