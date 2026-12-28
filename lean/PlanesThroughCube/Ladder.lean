import PlanesThroughCube.Core
import CubeCheck.Data

/-!
# Ladders

The ends of the half-planes for the walls `0, …, 8` form a ladder. If `c ≤ c₁`, its steps are at most
one column wide, if `c₁ ≤ c`, at least one column. Two tables bound what such a ladder can collect.
-/
open Finset
namespace Cube

/-- The weights as real numbers. -/
def WR (i j k : ℕ) : ℝ := w i j k

theorem jump_WR (p q k : ℕ) : jump WR p q k = jumpZ p q k := by
  unfold jump jumpZ WR; split_ifs <;> push_cast <;> rfl

theorem w_out {i j k : ℕ} (h : 8 ≤ i ∨ 8 ≤ j ∨ 8 ≤ k) : w i j k = 0 := by
  unfold w
  rw [ite_eq_right]
  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem w_sym12 (i j k : ℕ) : w i j k = w j i k := by
  by_cases h : 8 ≤ i ∨ 8 ≤ j ∨ 8 ≤ k
  · rw [w_out h, w_out (by omega)]
  · push Not at h
    have : ∀ i < 8, ∀ j < 8, ∀ k < 8, w i j k = w j i k := by decide +kernel
    exact this i h.1 j h.2.1 k h.2.2

theorem w_sym23 (i j k : ℕ) : w i j k = w i k j := by
  by_cases h : 8 ≤ i ∨ 8 ≤ j ∨ 8 ≤ k
  · rw [w_out h, w_out (by omega)]
  · push Not at h
    have : ∀ i < 8, ∀ j < 8, ∀ k < 8, w i j k = w i k j := by decide +kernel
    exact this i h.1 j h.2.1 k h.2.2

theorem w_refl : ∀ i < 8, ∀ j < 8, ∀ k < 8, w (7 - i) j k = w i j k := by decide +kernel

theorem w_nonneg (i j k : ℕ) : 0 ≤ w i j k := by
  by_cases h : 8 ≤ i ∨ 8 ≤ j ∨ 8 ≤ k
  · rw [w_out h]
  · push Not at h
    have : ∀ i < 8, ∀ j < 8, ∀ k < 8, 0 ≤ w i j k := by decide +kernel
    exact this i h.1 j h.2.1 k h.2.2

theorem jump_bounds : ∀ p < 8, ∀ q < 8, ∀ k < 9, jumpZ p q k ≤ up q k ∧ -jumpZ p q k ≤ down q k ∧
    jumpZ p q k ≤ up p k ∧ -jumpZ p q k ≤ down p k := by decide +kernel

theorem foldl_max_nonneg (l : List ℕ) (f : ℕ → ℤ) (a : ℤ) (ha : 0 ≤ a) :
    0 ≤ l.foldl (fun s p => max s (f p)) a := by
  induction l generalizing a with
  | nil => exact ha
  | cons x l ih => exact ih _ (le_max_of_le_left ha)

theorem up_nonneg (q k : ℕ) : 0 ≤ up q k := foldl_max_nonneg _ _ _ le_rfl
theorem down_nonneg (q k : ℕ) : 0 ≤ down q k := foldl_max_nonneg _ _ _ le_rfl

/-- The state of a column: `0` left of the cube, `1, …, 8` inside, `9` right of it. -/
def st (g : ℤ) : ℕ := if g < 0 then 0 else if g < 8 then g.toNat + 1 else 9

theorem st_lt (g : ℤ) : st g < 10 := by unfold st; split_ifs <;> omega

theorem aj_eq (q k : ℕ) (g : ℤ) : aj WR q k g = val q k (st g) := by
  unfold aj val st
  by_cases h0 : g < 0
  · simp [h0]
  · by_cases h8 : g < 8
    · have h1 : 0 ≤ g ∧ g < 8 := ⟨by omega, h8⟩
      have h2 : 1 ≤ g.toNat + 1 ∧ g.toNat + 1 ≤ 8 := by omega
      simp only [h0, h8, h1, h2, ite_true, ite_false, and_self, Nat.add_sub_cancel, jump_WR]
      push_cast; rfl
    · simp [h0, h8]

theorem slow_step : ∀ q < 8, ∀ k < 9, ∀ s < 10, val q k s + slow q (k + 1) s ≤ slow q k s ∧
    (1 ≤ s → val q k s + slow q (k + 1) (s - 1) ≤ slow q k s) := by decide +kernel
theorem slow_end : ∀ q < 8, ∀ s < 10, 0 ≤ slow q 9 s ∧ slow q 0 s ≤ slowMax q := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem fast_step : ∀ q < 8, ∀ k < 9, ∀ s < 10, ∀ u < 10, ¬(u < s ∨ u = s ∧ (s = 0 ∨ s = 9)) ∨
    val q k s + fast q (k + 1) u ≤ fast q k s := by decide +kernel
theorem fast_end : ∀ q < 8, ∀ s < 10, 0 ≤ fast q 9 s ∧ fast q 0 s ≤ fastMax q := by decide +kernel

theorem ladder (g : ℕ → ℤ) (q : ℕ) (t : ℕ → ℕ → ℤ) (B : ℤ)
    (h : ∀ k < 9, val q k (st (g k)) + t (k + 1) (st (g (k + 1))) ≤ t k (st (g k)))
    (h9 : 0 ≤ t 9 (st (g 9))) (h0 : t 0 (st (g 0)) ≤ B) :
    ∑ k ∈ range 9, aj WR q k (g k) ≤ B := by
  have : ∑ k ∈ range 9, val q k (st (g k)) ≤ B := by
    calc _ ≤ ∑ k ∈ range 9, (t k (st (g k)) - t (k + 1) (st (g (k + 1)))) :=
          sum_le_sum fun k hk => by have := h k (mem_range.1 hk); omega
      _ = t 0 (st (g 0)) - t 9 (st (g 9)) := sum_range_sub' (fun k => t k (st (g k))) 9
      _ ≤ B := by omega
  simp only [aj_eq]
  exact_mod_cast this

variable {m : ℕ} {c₁ c₂ c T : ℝ}

theorem En_step (hm : 0 < m) (h1 : 0 < c₁) (k : ℕ) (y : ℝ) :
    En m c₁ c₂ c T (k + 1) y / m = En m c₁ c₂ c T k y / m - c / c₁ := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold En; push_cast; field_simp; ring

theorem slow_ok (hm : 0 < m) (h1 : 0 < c₁) (hc : 0 < c) (h : c ≤ c₁) {q : ℕ} (hq : q < 8) (y : ℝ) :
    ∑ k ∈ range 9, aj WR q k (colm m (En m c₁ c₂ c T k y)) ≤ slowMax q := by
  refine ladder (fun k => colm m (En m c₁ c₂ c T k y)) q (slow q) _ (fun k hk => ?_)
    (slow_end q hq _ (st_lt _)).1 (slow_end q hq _ (st_lt _)).2
  have e := En_step (c₂ := c₂) (c := c) (T := T) hm h1 k y
  have d0 : 0 < c / c₁ := div_pos hc h1
  have d1 : c / c₁ ≤ 1 := (div_le_one h1).2 h
  have a1 : colm m (En m c₁ c₂ c T (k + 1) y) ≤ colm m (En m c₁ c₂ c T k y) := by
    unfold colm; have := Int.ceil_le_ceil (show En m c₁ c₂ c T (k + 1) y / m ≤ En m c₁ c₂ c T k y / m by linarith)
    omega
  have a2 : colm m (En m c₁ c₂ c T k y) ≤ colm m (En m c₁ c₂ c T (k + 1) y) + 1 := by
    unfold colm
    have := Int.ceil_le_ceil (show En m c₁ c₂ c T k y / m ≤ En m c₁ c₂ c T (k + 1) y / m + 1 by linarith)
    rw [Int.ceil_add_one] at this
    omega
  have s := slow_step q hq k hk _ (st_lt (colm m (En m c₁ c₂ c T k y)))
  generalize colm m (En m c₁ c₂ c T k y) = g at *
  generalize colm m (En m c₁ c₂ c T (k + 1) y) = g' at *
  have : st g' = st g ∨ 1 ≤ st g ∧ st g' = st g - 1 := by
    unfold st; split_ifs <;> omega
  rcases this with h | ⟨h, h'⟩
  · rw [h]; exact s.1
  · rw [h']; exact s.2 h

theorem fast_ok (hm : 0 < m) (h1 : 0 < c₁) (h : c₁ ≤ c) {q : ℕ} (hq : q < 8) (y : ℝ) :
    ∑ k ∈ range 9, aj WR q k (colm m (En m c₁ c₂ c T k y)) ≤ fastMax q := by
  refine ladder (fun k => colm m (En m c₁ c₂ c T k y)) q (fast q) _ (fun k hk => ?_)
    (fast_end q hq _ (st_lt _)).1 (fast_end q hq _ (st_lt _)).2
  have e := En_step (c₂ := c₂) (c := c) (T := T) hm h1 k y
  have d1 : 1 ≤ c / c₁ := (one_le_div h1).2 h
  have a1 : colm m (En m c₁ c₂ c T (k + 1) y) + 1 ≤ colm m (En m c₁ c₂ c T k y) := by
    unfold colm
    have := Int.ceil_le_ceil (show En m c₁ c₂ c T (k + 1) y / m + 1 ≤ En m c₁ c₂ c T k y / m by linarith)
    rw [Int.ceil_add_one] at this
    omega
  refine (fast_step q hq k hk _ (st_lt _) _ (st_lt _)).resolve_left (not_not.2 ?_)
  generalize colm m (En m c₁ c₂ c T k y) = g at *
  generalize colm m (En m c₁ c₂ c T (k + 1) y) = g' at *
  unfold st; split_ifs <;> omega

/-- `core` for our weights. -/
theorem core_WR (hm : 0 < m) (hc : 0 < c) (h2 : 0 < c₂) (h21 : c₂ ≤ c₁) {R : ℕ → ℝ}
    (hR : ∀ q < 8, ∀ y : ℝ, ∑ k ∈ range 9, aj WR q k (colm m (En m c₁ c₂ c T k y)) ≤ R q)
    {e e' : ℝ} (he : (e = 0 ∧ e' = 1) ∨ (e = 1 ∧ e' = 0)) :
    S WR m c₁ c₂ c T e 0 + S WR m c₁ c₂ c T e' 1 ≤ Ar WR m c₁ c₂ c T / (c₁ * c₂)
      + 5 / 4 * (∑ q ∈ range 8, ∑ k ∈ range 9, ((up q k : ℝ) + down q k)) + (m - 1) * ∑ q ∈ range 8, R q := by
  refine core (P := fun q k => up q k) (Q := fun q k => down q k) hm ?_ hc h2 h21 ?_ ?_ ?_ ?_ ?_ ?_ hR he
  · intro p q; unfold WR; rw [w_out (by omega), Int.cast_zero]
  · intro q k; exact_mod_cast up_nonneg q k
  · intro q k; exact_mod_cast down_nonneg q k
  all_goals
    intro p hp q hq k hk
    obtain ⟨h1, h2, h3, h4⟩ := jump_bounds p hp q hq k hk
    rw [jump_WR]
    first
      | exact_mod_cast h1
      | exact_mod_cast h2
      | exact_mod_cast h3
      | exact_mod_cast h4

end Cube
