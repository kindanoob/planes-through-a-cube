import PlanesThroughCube.Final
import PlanesThroughCube.Search

/-!
# At least `0.5825 n - 9` planes

`P n` is the smallest number of planes that together cut every one of the `n³` unit cells of the cube
`[0,n]³`. All definitions are in `PlanesThroughCube/Statement.lean`.
-/
namespace Cube

/-- **Main theorem.** Planes that together cut every cell of `[0,n]³` are at least `0.5825 n - 9` many. -/
theorem planes_ge (n : ℕ) (planes : Finset Plane) (h : CutAll n planes) :
    0.5825 * (n : ℝ) - 9 ≤ planes.card := count runAll_true n h

/-- The same for the smallest number `P n`. -/
theorem P_ge (n : ℕ) : 0.5825 * (n : ℝ) - 9 ≤ P n := by
  obtain ⟨planes, hc, h⟩ := Nat.sInf_mem (s := {K | ∃ planes : Finset Plane, planes.card = K ∧ CutAll n planes})
    ⟨n, layers n⟩
  unfold P
  rw [← hc]; exact planes_ge n planes h

/-- `n` planes are enough. -/
theorem P_le (n : ℕ) : P n ≤ n := Nat.sInf_le (layers n)

/-- Better than the old limit `n/2` as soon as `n ≥ 110`. -/
theorem P_gt_half (n : ℕ) (hn : 110 ≤ n) : (n : ℝ) / 2 < P n := by
  have h := P_ge n
  have : (110 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end Cube

#print axioms Cube.P_ge
#print axioms Cube.P_gt_half
