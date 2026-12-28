import PlanesThroughCube.Sound

/-!
# Planes that are almost flat

Lemma 2 of the written proof: a plane with `a + b < 1/8` can be tilted until `a + b = 1/8`,
and the weighted sum does not get smaller.
-/
open Finset
namespace Cube

theorem dd_sum : ∀ i < 8, ∀ k < 9, (List.range 9).foldl (fun s j => s + dd i j k) 0 = 0 := by
  decide +kernel

theorem dd_sum' {i k : ℕ} (hi : i < 8) (hk : k < 9) : ∑ j ∈ range 9, (dd i j k : ℝ) = 0 := by
  have := dd_sum i hi k hk
  have e : ∑ j ∈ range 9, dd i j k = 0 := by
    rw [← this]; simp [sum_range_succ, List.range_succ]
  exact_mod_cast e

/-- If the plane is above the wall `k` everywhere, the sum does not depend on the height. -/
theorem Nk_above {a b s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {k : ℕ} (hk : k < 9)
    (h : (k : ℝ) ≤ s - 8 * (a + b)) :
    Nk a b s k = b * (-2 * ∑ i ∈ range 8, ∑ j ∈ range 9, (dd i j k : ℝ) * j) := by
  unfold Nk
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have e : ∀ j ∈ range 9, (dd i j k : ℝ) * psi (s - i * a - j * b - k) a =
      (2 * (s - k) - (2 * i + 1) * a) * (dd i j k : ℝ) + -2 * b * ((dd i j k : ℝ) * j) := by
    intro j hj
    have hj' := mem_range.1 hj
    have i1 : (i : ℝ) + 1 ≤ 8 := by exact_mod_cast hi'
    have j1 : (j : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.1 hj'
    have := mul_le_mul_of_nonneg_right i1 ha.le
    have := mul_le_mul_of_nonneg_right j1 hb
    rw [psi_pos ha (by linarith)]; ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, dd_sum' hi' hk]
  ring

theorem Nk_below {a b s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {k : ℕ} (h : s ≤ k) : Nk a b s k = 0 := by
  unfold Nk
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have h1 : (0 : ℝ) ≤ i * a := mul_nonneg (Nat.cast_nonneg _) ha.le
  have h2 : (0 : ℝ) ≤ j * b := mul_nonneg (Nat.cast_nonneg _) hb
  rw [psi_neg ha (by linarith), mul_zero]

theorem ineq (hrun : runAll () = true) {a b s : ℝ} (h0 : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs0 : 0 ≤ s) (hs : s ≤ 8 * (1 + a + b)) :
    233 * (1 + a + b) * NN a b s ≤ 100 * 313375792 * b := by
  rcases le_or_gt 1 (8 * (a + b)) with h8 | h8
  · exact box_real hrun h0 hab hb h8 hs0 hs
  have hb0 : 0 < b := h0.trans_le hab
  rcases le_total (NN a b s) 0 with hN | hN
  · have : 233 * (1 + a + b) * NN a b s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hN
    linarith
  set K := ⌊s⌋₊ with hK
  have k1 : (K : ℝ) ≤ s := Nat.floor_le hs0
  have k2 : s < K + 1 := Nat.lt_floor_add_one s
  have k3 : K < 9 := by
    have : (K : ℝ) < 9 := by linarith
    exact_mod_cast this
  have hsum : 0 < 8 * (a + b) := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (8 * (a + b)) := ⟨_, rfl⟩
  have c1 : c * (8 * (a + b)) = 1 := by rw [hc]; field_simp
  have c2 : 1 < c := by rw [hc, lt_div_iff₀ hsum]; linarith
  have c0 : 0 < c := by linarith
  obtain ⟨g, hg0, hg1, hg⟩ : ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1 ∧ ∀ k < 9, Nk (c * a) (c * b) (K + g) k = c * Nk a b s k := by
    have far : ∀ g : ℝ, 0 ≤ g → g ≤ 1 → ∀ k < 9, k ≠ K → Nk (c * a) (c * b) (K + g) k = c * Nk a b s k := by
      intro g g0 g1 k hk hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k : ℝ) + 1 ≤ K := by exact_mod_cast h
        rw [Nk_above (mul_pos c0 h0) (mul_pos c0 hb0).le hk (by linarith), Nk_above h0 hb0.le hk (by linarith)]
        ring
      · have : (K : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [Nk_below (mul_pos c0 h0) (mul_pos c0 hb0).le (by linarith), Nk_below h0 hb0.le (by linarith),
          mul_zero]
    rcases le_or_gt (s - 8 * (a + b)) K with h | h
    · have g0 : 0 ≤ c * (s - K) := mul_nonneg c0.le (by linarith)
      have g1 : c * (s - K) ≤ 1 := by
        rw [← c1]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le
      refine ⟨c * (s - K), g0, g1, fun k hk => ?_⟩
      by_cases hkK : k = K
      · subst hkK
        unfold Nk
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [show (K : ℝ) + c * (s - K) - i * (c * a) - j * (c * b) - K = c * (s - i * a - j * b - K) by ring,
          psi_scale _ _ c0]
        ring
      · exact far _ g0 g1 k hk hkK
    · refine ⟨1, zero_le_one, le_rfl, fun k hk => ?_⟩
      by_cases hkK : k = K
      · subst hkK
        rw [Nk_above (mul_pos c0 h0) (mul_pos c0 hb0).le hk (by linarith), Nk_above h0 hb0.le hk h.le]
        ring
      · exact far _ zero_le_one le_rfl k hk hkK
  have hN' : NN (c * a) (c * b) (K + g) = c * NN a b s := by
    unfold NN
    rw [mul_sum]
    exact sum_congr rfl fun k hk => hg k (mem_range.1 hk)
  have k4 : (K : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.1 k3
  have ca := mul_pos c0 h0
  have main := box_real hrun (a := c * a) (b := c * b) (s := K + g) ca
    (mul_le_mul_of_nonneg_left hab c0.le) (by linarith) (by linarith) (by positivity) (by linarith)
  rw [hN'] at main
  have m2 : 233 * (1 + c * a + c * b) * NN a b s ≤ 100 * 313375792 * b := by
    have : c * (233 * (1 + c * a + c * b) * NN a b s) ≤ c * (100 * 313375792 * b) := by linarith
    exact le_of_mul_le_mul_left this c0
  refine le_trans ?_ m2
  refine mul_le_mul_of_nonneg_right ?_ hN
  nlinarith
end Cube
