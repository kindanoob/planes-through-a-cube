import PlanesThroughCube.Sound

/-!
# Planes that are almost flat

Lemma 2 of the written proof: a plane with `a + b < 1/M` can be tilted until `a + b = 1/M`,
and the weighted sum does not get smaller.
-/
open Finset
namespace Cube

variable {T : Table}

theorem dd_eq (i j k : ℕ) : T.dd i j k = jump T.W j i k - if j = 0 then 0 else jump T.W (j - 1) i k := by
  unfold Table.dd Table.dp Table.dm Table.plus Table.minus jump Table.W Table.below
  generalize T.w j i k = u
  generalize T.w j i (k - 1) = v
  generalize T.w (j - 1) i k = x
  generalize T.w (j - 1) i (k - 1) = y
  have h : ∀ p q : ℕ, ((p - q : ℕ) : ℝ) - (q - p : ℕ) = p - q := by
    intro p q
    rcases le_total p q with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  rw [h]
  split_ifs <;> push_cast <;> ring

theorem jump_out (i k : ℕ) : jump T.W T.M i k = 0 := by
  unfold jump
  rw [W_out T (by omega), W_out T (by omega)]; simp

theorem dd_sum (i k : ℕ) : ∑ j ∈ range (T.M + 1), T.dd i j k = 0 := by
  have h := abel (M := T.M) (fun j => jump T.W j i k) (fun _ => 1) (jump_out i k)
  simp only [sub_self, mul_zero, mul_one, sum_const_zero] at h
  simp only [dd_eq]
  exact h.symm

/-- If the plane is above the wall `k` everywhere, the sum does not depend on the height. -/
theorem Nk_above {a b s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {k : ℕ}
    (h : (k : ℝ) ≤ s - T.M * (a + b)) :
    Nk T a b s k = b * (-2 * ∑ i ∈ range T.M, ∑ j ∈ range (T.M + 1), T.dd i j k * j) := by
  unfold Nk
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have e : ∀ j ∈ range (T.M + 1), T.dd i j k * psi (s - i * a - j * b - k) a =
      (2 * (s - k) - (2 * i + 1) * a) * T.dd i j k + -2 * b * (T.dd i j k * j) := by
    intro j hj
    have hj' := mem_range.1 hj
    have i1 : (i : ℝ) + 1 ≤ T.M := by exact_mod_cast hi'
    have j1 : (j : ℝ) ≤ T.M := by exact_mod_cast Nat.lt_succ_iff.1 hj'
    have := mul_le_mul_of_nonneg_right i1 ha.le
    have := mul_le_mul_of_nonneg_right j1 hb
    rw [psi_pos ha (by linarith)]; ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum, dd_sum]
  ring

theorem Nk_below {a b s : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {k : ℕ} (h : s ≤ k) : Nk T a b s k = 0 := by
  unfold Nk
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have h1 : (0 : ℝ) ≤ i * a := mul_nonneg (Nat.cast_nonneg _) ha.le
  have h2 : (0 : ℝ) ≤ j * b := mul_nonneg (Nat.cast_nonneg _) hb
  rw [psi_neg ha (by linarith), mul_zero]

theorem ineq {num : ℕ} (hrun : T.search num = true) (hM : 0 < T.M) {a b s : ℝ} (h0 : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs0 : 0 ≤ s) (hs : s ≤ T.M * (1 + a + b))
    (hm : 2 * s ≤ T.M * (1 + a + b) ∨ T.M * (a + b) ≤ 1) :
    T.M * num * (1 + a + b) * NN T a b s ≤ 20000 * T.total * b := by
  have hM' : (0 : ℝ) < T.M := by exact_mod_cast hM
  have hn : (0 : ℝ) ≤ T.M * num := by positivity
  rcases le_or_gt 1 (T.M * (a + b)) with h8 | h8
  · exact box_real hrun hM h0 hab hb h8 hs0 hs (hm.imp_right fun h => le_antisymm h h8)
  have hb0 : 0 < b := h0.trans_le hab
  rcases le_total (NN T a b s) 0 with hN | hN
  · have : T.M * num * (1 + a + b) * NN T a b s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn (by linarith)) hN
    have : (0 : ℝ) ≤ 20000 * T.total * b := by positivity
    linarith
  set K := ⌊s⌋₊ with hK
  have k1 : (K : ℝ) ≤ s := Nat.floor_le hs0
  have k2 : s < K + 1 := Nat.lt_floor_add_one s
  have k4 : (K : ℝ) ≤ T.M := by
    have : (K : ℝ) < T.M + 1 := by linarith
    have : K < T.M + 1 := by exact_mod_cast this
    exact_mod_cast Nat.lt_succ_iff.1 this
  have hsum : 0 < T.M * (a + b) := mul_pos hM' (by linarith)
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (T.M * (a + b)) := ⟨_, rfl⟩
  have c1 : c * (T.M * (a + b)) = 1 := by rw [hc]; exact one_div_mul_cancel hsum.ne'
  have c2 : 1 < c := by rw [hc, lt_div_iff₀ hsum]; linarith
  have c0 : 0 < c := by linarith
  obtain ⟨g, hg0, hg1, hg⟩ : ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1 ∧ ∀ k : ℕ, Nk T (c * a) (c * b) (K + g) k = c * Nk T a b s k := by
    have far : ∀ g : ℝ, 0 ≤ g → g ≤ 1 → ∀ k : ℕ, k ≠ K → Nk T (c * a) (c * b) (K + g) k = c * Nk T a b s k := by
      intro g g0 g1 k hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k : ℝ) + 1 ≤ K := by exact_mod_cast h
        rw [Nk_above (mul_pos c0 h0) (mul_pos c0 hb0).le (by linarith), Nk_above h0 hb0.le (by linarith)]
        ring
      · have : (K : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [Nk_below (mul_pos c0 h0) (mul_pos c0 hb0).le (by linarith), Nk_below h0 hb0.le (by linarith),
          mul_zero]
    rcases le_or_gt (s - T.M * (a + b)) K with h | h
    · have g0 : 0 ≤ c * (s - K) := mul_nonneg c0.le (by linarith)
      have g1 : c * (s - K) ≤ 1 := by
        rw [← c1]; exact mul_le_mul_of_nonneg_left (by linarith) c0.le
      refine ⟨c * (s - K), g0, g1, fun k => ?_⟩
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
      · exact far _ g0 g1 k hkK
    · refine ⟨1, zero_le_one, le_rfl, fun k => ?_⟩
      by_cases hkK : k = K
      · subst hkK
        rw [Nk_above (mul_pos c0 h0) (mul_pos c0 hb0).le (by linarith), Nk_above h0 hb0.le h.le]
        ring
      · exact far _ zero_le_one le_rfl k hkK
  have hN' : NN T (c * a) (c * b) (K + g) = c * NN T a b s := by
    unfold NN
    rw [mul_sum]
    exact sum_congr rfl fun k _ => hg k
  have ca := mul_pos c0 h0
  have hcb : c * b ≤ 1 := by
    have m1 : (1 : ℝ) ≤ T.M := by exact_mod_cast hM
    have : c * a + c * b = 1 / T.M := by rw [eq_div_iff hM'.ne']; linarith
    have : 1 / (T.M : ℝ) ≤ 1 := (div_le_one hM').2 m1
    linarith
  have main := box_real hrun hM (a := c * a) (b := c * b) (s := K + g) ca
    (mul_le_mul_of_nonneg_left hab c0.le) hcb (by linarith) (by positivity) (by linarith) (Or.inr (by linarith))
  rw [hN'] at main
  have m2 : T.M * num * (1 + c * a + c * b) * NN T a b s ≤ 20000 * T.total * b := by
    have : c * (T.M * num * (1 + c * a + c * b) * NN T a b s) ≤ c * (20000 * T.total * b) := by linarith
    exact le_of_mul_le_mul_left this c0
  refine le_trans ?_ m2
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hn) hN
  nlinarith
end Cube
