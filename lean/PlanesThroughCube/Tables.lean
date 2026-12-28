import PlanesThroughCube.Imports
import CubeCheck.Table

/-!
# Simple facts about the tables
-/
open Finset
namespace Cube

theorem fold_succ {α : Type} (n : ℕ) (f : ℕ → α → α) (a : α) :
    (n + 1).fold (fun i _ s => f i s) a = f n (n.fold (fun i _ s => f i s) a) := by
  rw [Nat.fold_succ]

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sumTo at *; rw [fold_succ n (fun i s => s + f i), ih, sum_range_succ]

theorem le_maxTo {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (h : i < n) : f i ≤ maxTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold maxTo at *
    rw [fold_succ n (fun i s => max s (f i))]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem memo_get {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (h : i < n) : (memo n f).getD i 0 = f i := by
  unfold memo
  simp [Array.getD, h]

theorem place12 (x y z : ℕ) : place x y z = place y x z := by
  unfold place
  have h1 : max x (max y z) = max y (max x z) := by omega
  have h2 : min x (min y z) = min y (min x z) := by omega
  rw [h1, h2, show x + y + z = y + x + z by omega]

theorem place23 (x y z : ℕ) : place x y z = place x z y := by
  unfold place
  rw [max_comm y z, min_comm y z, show x + y + z = x + z + y by omega]

variable (T : Table)

theorem w12 (i j k : ℕ) : T.w i j k = T.w j i k := by
  unfold Table.w
  rw [place12]
  by_cases h : i < T.M ∧ j < T.M ∧ k < T.M
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.1, h'.1, h'.2.2⟩)]

theorem w23 (i j k : ℕ) : T.w i j k = T.w i k j := by
  unfold Table.w
  rw [place23]
  by_cases h : i < T.M ∧ j < T.M ∧ k < T.M
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.2, h.2.1⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.2, h'.2.1⟩)]

theorem w_refl {i : ℕ} (h : i < T.M) (j k : ℕ) : T.w (T.M - 1 - i) j k = T.w i j k := by
  unfold Table.w
  have e : fold T.M (T.M - 1 - i) = fold T.M i := by unfold fold; omega
  rw [e]
  by_cases h' : j < T.M ∧ k < T.M
  · rw [ite_eq_left ⟨by omega, h'⟩, ite_eq_left ⟨h, h'⟩]
  · rw [ite_eq_right (fun h'' => h' h''.2), ite_eq_right (fun h'' => h' h''.2)]

theorem w_out {i j k : ℕ} (h : T.M ≤ i ∨ T.M ≤ j ∨ T.M ≤ k) : T.w i j k = 0 := by
  unfold Table.w; rw [ite_eq_right]; omega

/-- The weights as real numbers. -/
def Table.W (i j k : ℕ) : ℝ := T.w i j k

theorem W12 (i j k : ℕ) : T.W i j k = T.W j i k := by unfold Table.W; rw [w12]
theorem W23 (i j k : ℕ) : T.W i j k = T.W i k j := by unfold Table.W; rw [w23]
theorem W_nonneg (i j k : ℕ) : 0 ≤ T.W i j k := Nat.cast_nonneg _
theorem W_out {i j k : ℕ} (h : T.M ≤ i ∨ T.M ≤ j ∨ T.M ≤ k) : T.W i j k = 0 := by
  unfold Table.W; rw [w_out T h, Nat.cast_zero]

theorem total_eq : (T.total : ℝ) = ∑ i ∈ range T.M, ∑ j ∈ range T.M, ∑ k ∈ range T.M, T.W i j k := by
  unfold Table.total Table.W; simp only [sumTo_eq]; push_cast; rfl

end Cube
