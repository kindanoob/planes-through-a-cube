import PlanesThroughCube.AnyPlane

/-!
# From one plane to the number of planes
-/
open Finset
namespace Cube

variable {T : Table}

/-- The weight of all cells. -/
theorem total (T : Table) (m : ℕ) : ∑ i ∈ range (T.M * m), ∑ j ∈ range (T.M * m), ∑ k ∈ range (T.M * m),
    T.W (i / m) (j / m) (k / m) = m ^ 3 * T.total := by
  have one : ∀ f : ℕ → ℝ, ∑ i ∈ range (T.M * m), f (i / m) = m * ∑ p ∈ range T.M, f p := by
    intro f
    rw [sum_blocks m (fun i => f (i / m)), mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl fun r hr => by rw [block_div (mem_range.1 hr)]]
    simp
  rw [total_eq, one (fun p => ∑ j ∈ range (T.M * m), ∑ k ∈ range (T.M * m), T.W p (j / m) (k / m))]
  have h2 : ∀ p, ∑ j ∈ range (T.M * m), ∑ k ∈ range (T.M * m), T.W p (j / m) (k / m) =
      m * (m * ∑ q ∈ range T.M, ∑ r ∈ range T.M, T.W p q r) := by
    intro p
    rw [one (fun q => ∑ k ∈ range (T.M * m), T.W p q (k / m)),
      sum_congr rfl fun q _ => one (fun r => T.W p q r), ← mul_sum]
  rw [sum_congr rfl fun p _ => h2 p, ← mul_sum, ← mul_sum]
  ring

theorem count_multiple {num E Z : ℕ} (H : Checked T num E Z) {m : ℕ} (hm : 0 < m) {planes : Finset Plane}
    (h : CutAll (T.M * m) planes) : 2 * (m ^ 3 * T.total : ℝ) ≤ planes.card * lim T num E Z m := by
  have h1 : ∀ p ∈ planes, 2 * wt T m p.a p.b p.c p.t ≤ lim T num E Z m := fun p _ => good_all H hm p.ne p.t
  have h2 : ∑ i ∈ range (T.M * m), ∑ j ∈ range (T.M * m), ∑ k ∈ range (T.M * m), T.W (i / m) (j / m) (k / m) ≤
      ∑ p ∈ planes, wt T m p.a p.b p.c p.t := by
    have swap : ∀ F : Plane → ℕ → ℕ → ℕ → ℝ, ∑ p ∈ planes, ∑ i ∈ range (T.M * m), ∑ j ∈ range (T.M * m),
        ∑ k ∈ range (T.M * m), F p i j k = ∑ i ∈ range (T.M * m), ∑ j ∈ range (T.M * m), ∑ k ∈ range (T.M * m),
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
    have e : T.W (i / m) (j / m) (k / m) * ind (Meets p.a p.b p.c p.t i j k) = T.W (i / m) (j / m) (k / m) := by
      rw [ind_true (p := Meets p.a p.b p.c p.t i j k) hc, mul_one]
    calc _ = _ := e.symm
      _ ≤ _ := single_le_sum (f := fun p : Plane => T.W (i / m) (j / m) (k / m) * ind (Meets p.a p.b p.c p.t i j k))
        (fun p _ => mul_nonneg (W_nonneg T _ _ _) (ind_nonneg _)) hp
  rw [total] at h2
  calc _ ≤ 2 * ∑ p ∈ planes, wt T m p.a p.b p.c p.t := by linarith
    _ = ∑ p ∈ planes, 2 * wt T m p.a p.b p.c p.t := mul_sum _ _ _
    _ ≤ ∑ _p ∈ planes, lim T num E Z m := sum_le_sum h1
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- From `n = M m` to every `n`. `C` is the constant of the claim. The last condition is about the numbers
of the table only. -/
theorem count {num E Z C : ℕ} (H : Checked T num E Z) (ht : 0 < T.total)
    (hC : num * (T.M - 1) ≤ 10000 * C)
    (hq : ∀ m : ℝ, 1 ≤ m → (num / 10000 * T.M * m - (C - num / 10000 * (T.M - 1))) * ((m - 1) * E + Z) ≤
      (C - num / 10000 * (T.M - 1)) * (m ^ 2 * (20000 * T.total / (T.M * num))))
    (n : ℕ) {planes : Finset Plane} (h : CutAll n planes) :
    (num : ℝ) / 10000 * n - C ≤ planes.card := by
  have hM := H.hM
  have hM' : (0 : ℝ) < T.M := by exact_mod_cast hM
  have hnum : (0 : ℝ) < num := by exact_mod_cast H.hnum
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < T.M ∧ n = T.M * m + r :=
    ⟨n / T.M, n % T.M, Nat.mod_lt _ hM, (Nat.div_add_mod n T.M).symm⟩
  have hK : (0 : ℝ) ≤ planes.card := Nat.cast_nonneg _
  have r7 : (r : ℝ) ≤ T.M - 1 := by
    have : r + 1 ≤ T.M := hr
    have : (r : ℝ) + 1 ≤ T.M := by exact_mod_cast this
    linarith
  have r8 := mul_le_mul_of_nonneg_left r7 (show (0 : ℝ) ≤ num / 10000 by positivity)
  push_cast
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C - num / 10000 * (T.M - 1) := ⟨_, rfl⟩
  rw [← hD] at hq
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : (num : ℝ) * (T.M - 1) ≤ 10000 * C := by
      have := (Nat.cast_le (α := ℝ)).2 hC
      rw [Nat.cast_mul, Nat.cast_sub hM] at this
      push_cast at this; linarith
    push_cast; linarith
  · have h' : CutAll (T.M * m) planes := fun i hi j hj k hk => h i (by omega) j (by omega) k (by omega)
    have c := count_multiple H hm h'
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have q := hq m m1
    by_contra hc
    push Not at hc
    have hc' : (planes.card : ℝ) < num / 10000 * T.M * m - D := by rw [hD]; linarith
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = m ^ 2 * (20000 * T.total / (T.M * num)) := ⟨_, rfl⟩
    have e : num / 10000 * T.M * m * X = 2 * (m ^ 3 * T.total) := by rw [hX]; field_simp; ring
    unfold lim at c
    rw [← hX] at c q
    have p1 : 0 ≤ (m - 1) * (E : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have p2 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
    have p3 : (0 : ℝ) < T.total := by exact_mod_cast ht
    have p4 : 0 < X := by rw [hX]; positivity
    have := mul_lt_mul_of_pos_right hc' (show 0 < X + (m - 1) * E + Z by linarith)
    linarith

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
