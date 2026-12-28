import PlanesThroughCube.OnePlane
import PlanesThroughCube.Statement

/-!
# The limit for every plane, by symmetry
-/
open Finset
namespace Cube

/-- `a x + b y + c z = t` meets the inside of the cell `(i,j,k)`. -/
def Meets (a b c t : ℝ) (i j k : ℕ) : Prop :=
  ∃ x y z : ℝ, (i < x ∧ x < i + 1) ∧ (j < y ∧ y < j + 1) ∧ (k < z ∧ z < k + 1) ∧ a * x + b * y + c * z = t

/-- The weight of the cells that a plane cuts. -/
noncomputable def wt (m : ℕ) (a b c t : ℝ) : ℝ :=
  ∑ i ∈ range (8 * m), ∑ j ∈ range (8 * m), ∑ k ∈ range (8 * m), WR (i / m) (j / m) (k / m) *
    ind (Meets a b c t i j k)

def Good (m : ℕ) (a b c : ℝ) : Prop := ∀ t, 2 * wt m a b c t ≤ lim m

variable {m : ℕ} {a b c t : ℝ}

theorem wt12 : wt m a b c t = wt m b a c t := by
  unfold wt
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [WR12]; congr 1; apply ind_congr
  constructor <;> rintro ⟨x, y, z, hx, hy, hz, h⟩ <;> exact ⟨y, x, z, hy, hx, hz, by linarith⟩

theorem wt23 : wt m a b c t = wt m a c b t := by
  unfold wt
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [WR23]; congr 1; apply ind_congr
  constructor <;> rintro ⟨x, y, z, hx, hy, hz, h⟩ <;> exact ⟨x, z, y, hx, hz, hy, by linarith⟩

theorem refl_div {i : ℕ} (hi : i < 8 * m) : (8 * m - 1 - i) / m = 7 - i / m := by
  have hm : 0 < m := by omega
  have h1 := Nat.div_add_mod i m
  have h2 := Nat.mod_lt i hm
  have h3 : i / m < 8 := Nat.div_lt_of_lt_mul (by linarith)
  have e : 8 * m - 1 - i = (7 - i / m) * m + (m - 1 - i % m) := by
    obtain ⟨d, hd⟩ : ∃ d, 7 = i / m + d := ⟨7 - i / m, by omega⟩
    have : 8 * m = m * (i / m) + d * m + m := by
      calc 8 * m = (7 + 1) * m := by ring
        _ = (i / m + d + 1) * m := by rw [← hd]
        _ = _ := by ring
    rw [show 7 - i / m = d by omega]
    omega
  rw [e, block_div (by omega)]

theorem wt_neg : wt m a b c t = wt m (-a) b c (t - a * (8 * m : ℕ)) := by
  unfold wt
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hi' := mem_range.1 hi
  have hd : ∀ u < 8 * m, u / m < 8 := fun u hu => Nat.div_lt_of_lt_mul (by linarith)
  have hW : WR ((8 * m - 1 - i) / m) (j / m) (k / m) = WR (i / m) (j / m) (k / m) := by
    unfold WR
    rw [refl_div hi', w_refl _ (hd i hi') _ (hd j (mem_range.1 hj)) _ (hd k (mem_range.1 hk))]
  rw [hW]; congr 1; apply ind_congr
  have e : ((8 * m - 1 - i : ℕ) : ℝ) = (8 * m : ℕ) - 1 - i := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [show Meets a b c t (8 * m - 1 - i) j k ↔ _ from Iff.rfl]
  unfold Meets
  rw [e]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨(8 * m : ℕ) - x, y, z, ⟨by linarith, by linarith⟩, hy, hz, by linarith⟩
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    exact ⟨(8 * m : ℕ) - x, y, z, ⟨by linarith, by linarith⟩, hy, hz, by linarith⟩

theorem wt_scale {s : ℝ} (hs : 0 < s) : wt m (s * a) (s * b) (s * c) t = wt m a b c (t / s) := by
  unfold wt
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1; apply ind_congr
  constructor <;> rintro ⟨x, y, z, hx, hy, hz, h⟩ <;> refine ⟨x, y, z, hx, hy, hz, ?_⟩
  · rw [← h]; field_simp
  · rw [show s * a * x + s * b * y + s * c * z = s * (a * x + b * y + c * z) by ring, h]; field_simp

/-- Finitely many conditions that hold for all small `e > 0` hold for a common `e`. -/
theorem common {ι : Type} (s : Finset ι) (p : ι → ℝ → Prop)
    (h : ∀ x ∈ s, ∃ d > 0, ∀ e, 0 < e → e ≤ d → p x e) :
    ∃ d > 0, ∀ e, 0 < e → e ≤ d → ∀ x ∈ s, p x e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert y s _ ih =>
    obtain ⟨d1, h1, h1'⟩ := h y (by simp)
    obtain ⟨d2, h2, h2'⟩ := ih fun x hx => h x (by simp [hx])
    refine ⟨min d1 d2, lt_min h1 h2, fun e he hle x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h1' e he (hle.trans (min_le_left _ _))
    · exact h2' e he (hle.trans (min_le_right _ _)) x hx

theorem good_base (hrun : runAll () = true) (hm : 0 < m) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Good m a b 1 := by
  intro T
  have hb0 : 0 ≤ b := ha.trans hab
  have cell : ∀ i j k : ℕ, Meets a b 1 T i j k →
      0 < T - a * i - b * j - k ∧ T - a * i - b * j - k < 1 + a + b := by
    rintro i j k ⟨x, y, z, hx, hy, hz, h⟩
    have x1 := mul_le_mul_of_nonneg_left hx.1.le ha
    have x2 := mul_le_mul_of_nonneg_left hx.2.le ha
    have y1 := mul_le_mul_of_nonneg_left hy.1.le hb0
    have y2 := mul_le_mul_of_nonneg_left hy.2.le hb0
    constructor <;> linarith
  -- make `a` and `b` positive
  obtain ⟨d, hd, hd'⟩ := common (range (8 * m) ×ˢ range (8 * m) ×ˢ range (8 * m))
    (fun x e => Meets a b 1 T x.1 x.2.1 x.2.2 →
      0 < T - max a e * x.1 - max b e * x.2.1 - x.2.2 ∧
      T - max a e * x.1 - max b e * x.2.1 - x.2.2 < 1 + max a e + max b e) (by
    rintro ⟨i, j, k⟩ -
    dsimp only
    by_cases h : Meets a b 1 T i j k
    · obtain ⟨h1, h2⟩ := cell i j k h
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have ij : (0 : ℝ) < i + j + 1 := by linarith
      refine ⟨(T - a * i - b * j - k) / (i + j + 1), div_pos h1 ij, fun e he hle _ => ?_⟩
      rw [le_div_iff₀ ij] at hle
      have a1 : max a e ≤ a + e := max_le (by linarith) (by linarith)
      have b1 : max b e ≤ b + e := max_le (by linarith) (by linarith)
      have a2 := le_max_left a e
      have b2 := le_max_left b e
      have := mul_le_mul_of_nonneg_right a1 i0
      have := mul_le_mul_of_nonneg_right b1 j0
      have := mul_le_mul_of_nonneg_right a2 i0
      have := mul_le_mul_of_nonneg_right b2 j0
      constructor <;> nlinarith
    · exact ⟨1, one_pos, fun _ _ _ h' => absurd h' h⟩)
  obtain ⟨e, he, he1, hed⟩ : ∃ e, 0 < e ∧ e ≤ 1 ∧ e ≤ d :=
    ⟨min 1 d, lt_min one_pos hd, min_le_left _ _, min_le_right _ _⟩
  have key := one_plane hrun hm (a := max a e) (b := max b e) (lt_max_of_lt_right he)
    (max_le_max hab le_rfl) (max_le hb he1) T
  refine le_trans ?_ key
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  unfold wt cutw
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
  refine mul_le_mul_of_nonneg_left ?_ (WR_nonneg _ _ _)
  by_cases h : Meets a b 1 T i j k
  · have := hd' e he hed (i, j, k) (by simp only [mem_product]; exact ⟨hi, hj, hk⟩) h
    rw [ind_true h, ind_true this]
  · rw [ind_false h]; exact ind_nonneg _

theorem good_sorted (hrun : runAll () = true) (hm : 0 < m) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 0 < c) : Good m a b c := by
  intro t
  have h := good_base hrun hm (a := a / c) (b := b / c) (div_nonneg ha hc.le)
    (div_le_div_of_nonneg_right hab hc.le) ((div_le_one hc).2 hbc) (t / c)
  rw [← wt_scale hc] at h
  rwa [mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne', mul_one] at h

theorem good12 (h : Good m a b c) : Good m b a c := fun t => by rw [wt12]; exact h t
theorem good23 (h : Good m a b c) : Good m a c b := fun t => by rw [wt23]; exact h t
theorem good_neg (h : Good m (-a) b c) : Good m a b c := fun t => by rw [wt_neg]; exact h _

theorem perm {A B C : Prop} (h : A ∨ B ∨ C) :
    (A ∨ C ∨ B) ∧ (C ∨ A ∨ B) ∧ (B ∨ A ∨ C) ∧ (B ∨ C ∨ A) ∧ (C ∨ B ∨ A) := by tauto

theorem good_nonneg (hrun : runAll () = true) (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Good m a b c := by
  have pos : ∀ x y z : ℝ, 0 ≤ x → x ≤ y → y ≤ z → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < z := by
    intro x y z hx hxy hyz h
    by_contra hz
    push Not at hz
    rcases h with h | h | h <;> apply h <;> linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := perm h
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact good_sorted hrun hm ha h1 h2 (pos a b c ha h1 h2 h)
  · exact good_sorted hrun hm ha h1 h2 (pos a b c ha h1 h2 h)
  · exact good23 (good_sorted hrun hm ha h3 h2 (pos a c b ha h3 h2 p1))
  · exact good23 (good12 (good_sorted hrun hm hc h3 h1 (pos c a b hc h3 h1 p2)))
  · exact good12 (good_sorted hrun hm hb h1 h3 (pos b a c hb h1 h3 p3))
  · exact good12 (good23 (good_sorted hrun hm hb h2 h3 (pos b c a hb h2 h3 p4)))
  · exact good12 (good23 (good12 (good_sorted hrun hm hc h2 h1 (pos c b a hc h2 h1 p5))))
  · exact good12 (good23 (good12 (good_sorted hrun hm hc h2 h1 (pos c b a hc h2 h1 p5))))

/-- Every plane: twice the weight of the cells that it cuts is at most `lim m`. -/
theorem good_all (hrun : runAll () = true) (hm : 0 < m) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Good m a b c := by
  have s1 : ∀ x y z : ℝ, 0 ≤ y → 0 ≤ z → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → Good m x y z := by
    intro x y z hy hz h
    rcases le_total 0 x with hx | hx
    · exact good_nonneg hrun hm hx hy hz h
    · exact good_neg (good_nonneg hrun hm (neg_nonneg.2 hx) hy hz (by rwa [neg_ne_zero]))
  have s2 : ∀ x y z : ℝ, 0 ≤ z → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → Good m x y z := by
    intro x y z hz h
    rcases le_total 0 y with hy | hy
    · exact s1 x y z hy hz h
    · exact good12 (good_neg (good12 (s1 x (-y) z (neg_nonneg.2 hy) hz (by rwa [neg_ne_zero]))))
  rcases le_total 0 c with hc | hc
  · exact s2 a b c hc h
  · exact good23 (good12 (good_neg (good12 (good23
      (s2 a b (-c) (neg_nonneg.2 hc) (by rwa [neg_ne_zero]))))))

end Cube
