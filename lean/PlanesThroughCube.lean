import PlanesThroughCube.Final
import PlanesThroughCube.Search

/-!
# At least `0.6055 n - 36` and at least `0.5825 n - 9` planes

`P n` is the smallest number of planes that together cut every one of the `n³` unit cells of the cube
`[0,n]³`. All definitions are in `PlanesThroughCube/Statement.lean`.
-/
namespace Cube

theorem checked {T : Table} {M total num E Z : ℕ} (h : T.check M total num E Z = true) (hM : 0 < M)
    (hn : 0 < num) : Checked T num E Z ∧ T.M = M ∧ T.total = total := by
  unfold Table.check at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨⟨by omega, hn, h4, h3⟩, h1, h2⟩

/-- **First limit.** Planes that together cut every cell of `[0,n]³` are at least `0.6055 n - 36` many. -/
theorem planes_ge (n : ℕ) (planes : Finset Plane) (h : CutAll n planes) :
    0.6055 * (n : ℝ) - 36 ≤ planes.card := by
  obtain ⟨H, hM, ht⟩ := checked check32 (by norm_num) (by norm_num)
  have := count (C := 36) H (by omega) (by omega)
    (by
      intro m hm; rw [hM, ht]; push_cast
      linarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hm)]) n h
  push_cast at this
  linarith

/-- **Second limit**, better for small `n`. -/
theorem planes_ge' (n : ℕ) (planes : Finset Plane) (h : CutAll n planes) :
    0.5825 * (n : ℝ) - 9 ≤ planes.card := by
  obtain ⟨H, hM, ht⟩ := checked check8 (by norm_num) (by norm_num)
  have := count (C := 9) H (by omega) (by omega)
    (by
      intro m hm; rw [hM, ht]; push_cast
      linarith [mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hm)]) n h
  push_cast at this
  linarith

/-- The number `P n` belongs to a real set of planes. -/
theorem P_spec (n : ℕ) : ∃ planes : Finset Plane, planes.card = P n ∧ CutAll n planes :=
  Nat.sInf_mem (s := {K | ∃ planes : Finset Plane, planes.card = K ∧ CutAll n planes}) ⟨n, layers n⟩

/-- The first limit for the smallest number `P n`. -/
theorem P_ge (n : ℕ) : 0.6055 * (n : ℝ) - 36 ≤ P n := by
  obtain ⟨planes, hc, h⟩ := P_spec n
  rw [← hc]; exact planes_ge n planes h

/-- The second limit for the smallest number `P n`. -/
theorem P_ge' (n : ℕ) : 0.5825 * (n : ℝ) - 9 ≤ P n := by
  obtain ⟨planes, hc, h⟩ := P_spec n
  rw [← hc]; exact planes_ge' n planes h

/-- `n` planes are enough. -/
theorem P_le (n : ℕ) : P n ≤ n := Nat.sInf_le (layers n)

/-- Better than the old limit `n/2` as soon as `n ≥ 110`. -/
theorem P_gt_half (n : ℕ) (hn : 110 ≤ n) : (n : ℝ) / 2 < P n := by
  have h := P_ge' n
  have : (110 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The planes for `n` also cut the cube with `T.M * m` cells on each side, so the exact form of the limit can be used there. -/
theorem P_ge_multiple {T : Table} {num E Z m n K : ℕ} (H : Checked T num E Z) (hm : 0 < m) (hn : T.M * m ≤ n)
    (hK : (K : ℝ) * lim T num E Z m < 2 * (m ^ 3 * T.total)) (hl : 0 ≤ lim T num E Z m) : K < P n := by
  obtain ⟨planes, hc, h⟩ := P_spec n
  have c := count_multiple H hm (planes := planes)
    (fun i hi j hj k hk => h i (by omega) j (by omega) k (by omega))
  rw [hc] at c
  by_contra hh
  have h1 : (P n : ℝ) ≤ K := by exact_mod_cast not_lt.1 hh
  have := mul_le_mul_of_nonneg_right h1 hl
  linarith

/-- The number for `n = 1000` in the table of `README.md`. -/
theorem P_1000 : 584 ≤ P 1000 := by
  obtain ⟨H, hM, ht⟩ := checked check32 (by norm_num) (by norm_num)
  exact P_ge_multiple (m := 31) (K := 583) H (by norm_num) (by rw [hM]; norm_num)
    (by unfold lim; rw [hM, ht]; norm_num) (by unfold lim; rw [hM, ht]; norm_num)

/-- The number for `n = 10000` in the table of `README.md`. -/
theorem P_10000 : 6029 ≤ P 10000 := by
  obtain ⟨H, hM, ht⟩ := checked check32 (by norm_num) (by norm_num)
  exact P_ge_multiple (m := 312) (K := 6028) H (by norm_num) (by rw [hM]; norm_num)
    (by unfold lim; rw [hM, ht]; norm_num) (by unfold lim; rw [hM, ht]; norm_num)

end Cube

#print axioms Cube.P_ge
#print axioms Cube.P_ge'
#print axioms Cube.P_le
#print axioms Cube.P_1000
#print axioms Cube.P_10000
