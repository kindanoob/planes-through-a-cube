import PlanesThroughCube.AnyPlane

/-!
# From one plane to the number of planes
-/
open Finset
namespace Cube

theorem numbers : ∑ q ∈ range 8, ∑ k ∈ range 9, (up q k + down q k) = 72606924 ∧
    ∑ q ∈ range 8, fastMax q = 28832780 ∧ ∑ q ∈ range 8, slowMax q = 45728610 ∧
    ∑ p ∈ range 8, ∑ q ∈ range 8, ∑ r ∈ range 8, w p q r = 313375792 := by decide +kernel

theorem lim_eq (m : ℕ) : lim m = m ^ 2 * (100 * 313375792 / 233) + 15 / 4 * 72606924
    + (m - 1) * (28832780 + 2 * 45728610) := by
  obtain ⟨h1, h2, h3, -⟩ := numbers
  unfold lim
  have h1' : ∑ q ∈ range 8, ∑ k ∈ range 9, ((up q k : ℝ) + down q k) = 72606924 := by exact_mod_cast h1
  have h2' : ∑ q ∈ range 8, (fastMax q : ℝ) = 28832780 := by exact_mod_cast h2
  have h3' : ∑ q ∈ range 8, (slowMax q : ℝ) = 45728610 := by exact_mod_cast h3
  rw [h1', h2', h3']

/-- The weight of all cells. -/
theorem total (m : ℕ) : ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m),
    WR (i / m) (j / m) (k / m) = m ^ 3 * 313375792 := by
  have one : ∀ f : ℕ → ℝ, ∑ i ∈ range (8 * m), f (i / m) = m * ∑ p ∈ range 8, f p := by
    intro f
    rw [sum_blocks m (fun i => f (i / m)), mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl fun r hr => by rw [block_div (mem_range.1 hr)]]
    simp
  have h4 : ∑ p ∈ range 8, ∑ q ∈ range 8, ∑ r ∈ range 8, WR p q r = 313375792 := by
    unfold WR; exact_mod_cast numbers.2.2.2
  rw [← h4, one (fun p => ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m), WR p (j / m) (k / m))]
  have h2 : ∀ p, ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m), WR p (j / m) (k / m) =
      m * (m * ∑ q ∈ range 8, ∑ r ∈ range 8, WR p q r) := by
    intro p
    rw [one (fun q => ∑ k ∈ range (8 * m), WR p q (k / m)),
      sum_congr rfl fun q _ => one (fun r => WR p q r), ← mul_sum]
  rw [sum_congr rfl fun p _ => h2 p, ← mul_sum, ← mul_sum]
  ring

theorem count_multiple (hrun : runAll () = true) {m : ℕ} (hm : 0 < m) {planes : Finset Plane}
    (h : CutAll (8 * m) planes) : 2 * (m ^ 3 * 313375792 : ℝ) ≤ planes.card * lim m := by
  have h1 : ∀ p ∈ planes, 2 * wt m p.a p.b p.c p.t ≤ lim m := fun p _ => good_all hrun hm p.ne p.t
  have h2 : ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m), WR (i / m) (j / m) (k / m) ≤
      ∑ p ∈ planes, wt m p.a p.b p.c p.t := by
    have swap : ∀ F : Plane → ℕ → ℕ → ℕ → ℝ, ∑ p ∈ planes, ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m),
        ∑ k ∈ range (8 * m), F p i j k = ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m),
        ∑ p ∈ planes, F p i j k := by
      intro F
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_comm
    unfold wt
    rw [swap]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
    obtain ⟨p, hp, hc⟩ := h i (mem_range.1 hi) j (mem_range.1 hj) k (mem_range.1 hk)
    have e : WR (i / m) (j / m) (k / m) * ind (Meets p.a p.b p.c p.t i j k) = WR (i / m) (j / m) (k / m) := by
      rw [ind_true (p := Meets p.a p.b p.c p.t i j k) hc, mul_one]
    calc _ = _ := e.symm
      _ ≤ _ := single_le_sum (f := fun p : Plane => WR (i / m) (j / m) (k / m) * ind (Meets p.a p.b p.c p.t i j k))
        (fun p _ => mul_nonneg (WR_nonneg _ _ _) (ind_nonneg _)) hp
  rw [total] at h2
  calc _ ≤ 2 * ∑ p ∈ planes, wt m p.a p.b p.c p.t := by linarith
    _ = ∑ p ∈ planes, 2 * wt m p.a p.b p.c p.t := mul_sum _ _ _
    _ ≤ ∑ _p ∈ planes, lim m := sum_le_sum h1
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem count (hrun : runAll () = true) (n : ℕ) {planes : Finset Plane} (h : CutAll n planes) :
    0.5825 * n - 9 ≤ (planes.card : ℝ) := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 8 ∧ n = 8 * m + r := ⟨n / 8, n % 8, by omega, by omega⟩
  have hK : (0 : ℝ) ≤ planes.card := Nat.cast_nonneg _
  have r7 : (r : ℝ) ≤ 7 := by exact_mod_cast Nat.lt_succ_iff.1 hr
  push_cast
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have : (m : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hm
    linarith
  · have h' : CutAll (8 * m) planes := fun i hi j hj k hk => h i (by omega) j (by omega) k (by omega)
    have c := count_multiple hrun (by omega) h'
    rw [lim_eq] at c
    have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    by_contra hc
    push Not at hc
    have hc' : (planes.card : ℝ) < 4.66 * m - 4.9225 := by linarith
    have hl : (0 : ℝ) < m ^ 2 * (100 * 313375792 / 233) + 15 / 4 * 72606924
        + (m - 1) * (28832780 + 2 * 45728610) := by nlinarith
    have := mul_lt_mul_of_pos_right hc' hl
    nlinarith

/-- The planes `z = k + 1/2` cut every cell. So `P n` is the minimum of a set that is not empty. -/
theorem layers (n : ℕ) : ∃ planes : Finset Plane, planes.card = n ∧ CutAll n planes := by
  let f : ℕ → Plane := fun k => ⟨0, 0, 1, k + 1 / 2, Or.inr (Or.inr one_ne_zero)⟩
  have hf : Function.Injective f := by
    intro k l h
    have : (k : ℝ) + 1 / 2 = l + 1 / 2 := congrArg Plane.t h
    exact_mod_cast add_right_cancel this
  refine ⟨(range n).map ⟨f, hf⟩, by simp, fun i _ j _ k hk => ⟨f k, mem_map.2 ⟨k, mem_range.2 hk, rfl⟩, ?_⟩⟩
  exact ⟨i + 1 / 2, j + 1 / 2, k + 1 / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by simp only [f]; ring⟩

end Cube
