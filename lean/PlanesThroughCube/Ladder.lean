import PlanesThroughCube.Core
import PlanesThroughCube.Tables
import CubeCheck.Rounding

/-!
# The error terms

What the functions in `CubeCheck/Rounding.lean` say about real ladders.
-/
open Finset
namespace Cube

/-! ## Ladders with a fixed step -/

/-- Between two neighbours `a/b, a'/b'` of the Farey sequence of order `M`, a linear function with a slope of
at most `M` that is positive somewhere is positive at `(a+a')/(b+b')`, too. -/
theorem mediant {M a b a' b' : ℕ} {x y : ℤ} {β : ℝ} (h1 : a' * b = a * b' + 1) (h2 : M < b + b')
    (hb : 0 < b) (hb' : 0 < b') (hx : -(M : ℤ) ≤ x) (hx' : x ≤ M) (l : (a : ℝ) ≤ β * b) (r : β * b' ≤ a')
    (h : 0 < x * β + y) : 0 < x * (a + a' : ℕ) + y * (b + b' : ℕ) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hb0' : (0 : ℝ) < b' := by exact_mod_cast hb'
  have e1 : (a' : ℤ) * b = a * b' + 1 := by exact_mod_cast h1
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = x * a + y * b := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = x * a' + y * b' := ⟨_, rfl⟩
  have ex : x = R * b - L * b' := by rw [hL, hR]; linear_combination -x * e1
  by_contra hc
  have hs : L + R ≤ 0 := by rw [hL, hR]; push_cast at hc; linarith
  have key : 0 < L ∨ 0 < R := by
    by_contra hh
    push Not at hh
    rcases le_total 0 x with h0 | h0
    · have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
      have : (x : ℝ) * a' + y * b' ≤ 0 := by have := hh.2; rw [hR] at this; exact_mod_cast this
      have := mul_le_mul_of_nonneg_left r h0'
      have := mul_pos h hb0'
      linarith
    · have h0' : (x : ℝ) ≤ 0 := by exact_mod_cast h0
      have : (x : ℝ) * a + y * b ≤ 0 := by have := hh.1; rw [hL] at this; exact_mod_cast this
      have := mul_le_mul_of_nonpos_left l h0'
      have := mul_pos h hb0
      linarith
  have b1 : (0 : ℤ) < b := by exact_mod_cast hb
  have b2 : (0 : ℤ) < b' := by exact_mod_cast hb'
  have h2' : (M : ℤ) < b + b' := by exact_mod_cast h2
  rcases key with h | h
  · have : R ≤ -1 := by omega
    nlinarith
  · have : L ≤ -1 := by omega
    nlinarith

theorem collect_le {M u v q i k : ℕ} (A : Array ℕ) (hi : i ≤ M) (hk : k ≤ M) :
    collect M A q u v (i * u + k * v) ≤ rowMax M A u v q :=
  (le_maxTo (fun k => collect M A q u v (i * u + k * v)) (Nat.lt_succ_of_le hk)).trans
    (le_maxTo (fun i => maxTo (M + 1) fun k => collect M A q u v (i * u + k * v)) (Nat.lt_succ_of_le hi))

/-- If the numbers `u, v` order the pairs `(i,k)` like `α, δ`, then `rowMax` bounds every ladder with
the step `δ/α`. -/
theorem row_ok {M u v q : ℕ} {A : Array ℕ} {f : ℕ → ℕ → ℕ} {α δ : ℝ} (hα : 0 < α)
    (hf : ∀ k < M + 1, ∀ c < M, A.getD ((q * (M + 1) + k) * M + c) 0 = f k c)
    (ord : ∀ i ≤ M, ∀ k ≤ M, ∀ i' ≤ M, ∀ k' ≤ M, i * α + k * δ < i' * α + k' * δ → i * u + k * v < i' * u + k' * v)
    (p : ℝ) : ∑ k ∈ range (M + 1), ins M (fun c => (f k c : ℝ)) (⌈p - k * (δ / α)⌉ - 1) ≤ rowMax M A u v q := by
  classical
  let P : Finset (ℕ × ℕ) := (range (M + 1) ×ˢ range (M + 1)).filter fun x => x.1 * α + x.2 * δ < p * α
  have col : ∀ k c : ℕ, ⌈p - k * (δ / α)⌉ - 1 = (c : ℤ) → c * α + k * δ < p * α ∧
      p * α ≤ (c + 1 : ℕ) * α + k * δ := by
    intro k c h
    have h' : ⌈p - k * (δ / α)⌉ = (c : ℤ) + 1 := by omega
    rw [Int.ceil_eq_iff] at h'
    push_cast at h'
    have e : (p - k * (δ / α)) * α = p * α - k * δ := by field_simp
    have h1 := mul_lt_mul_of_pos_right h'.1 hα
    have h2 := mul_le_mul_of_nonneg_right h'.2 hα.le
    rw [e] at h1 h2
    push_cast
    constructor <;> linarith
  have zero : ∀ k : ℕ, (∀ c : ℕ, c < M → ⌈p - k * (δ / α)⌉ - 1 ≠ (c : ℤ)) →
      ins M (fun c => (f k c : ℝ)) (⌈p - k * (δ / α)⌉ - 1) = 0 := by
    intro k h
    unfold ins
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact h (⌈p - k * (δ / α)⌉ - 1).toNat (by omega) (by omega)
  by_cases hP : P.Nonempty
  · obtain ⟨⟨i, k⟩, hik, hmax⟩ := P.exists_max_image (fun x => x.1 * u + x.2 * v) hP
    simp only [P, mem_filter, mem_product, mem_range] at hik hmax
    obtain ⟨⟨hi, hk⟩, hlt⟩ := hik
    have hi' := Nat.lt_succ_iff.1 hi
    have hk' := Nat.lt_succ_iff.1 hk
    refine le_trans ?_ (Nat.cast_le.2 (collect_le (q := q) A hi' hk'))
    unfold collect
    rw [sumTo_eq]
    push_cast
    refine sum_le_sum fun n hn => ?_
    have hn' := mem_range.1 hn
    by_cases hc : ∃ c : ℕ, c < M ∧ ⌈p - n * (δ / α)⌉ - 1 = (c : ℤ)
    · obtain ⟨c, hc, e⟩ := hc
      obtain ⟨c1, c2⟩ := col n c e
      have x1 : c * u + n * v ≤ i * u + k * v := hmax (c, n) ⟨⟨by omega, hn'⟩, c1⟩
      have x2 : i * u + k * v < (c + 1) * u + n * v := by
        refine ord i hi' k hk' (c + 1) (by omega) n (by omega) (lt_of_lt_of_le hlt c2)
      have x3 : n * v ≤ i * u + k * v := le_trans (Nat.le_add_left _ _) x1
      have x4 : (i * u + k * v - n * v) / u = c := by
        refine Nat.div_eq_of_lt_le ?_ ?_
        · omega
        · omega
      rw [ite_eq_left x3, x4]
      simp only [hc, ite_true]
      rw [hf n hn' c hc, e]
      unfold ins
      rw [ite_eq_left ⟨by omega, by omega⟩]
      simp
    · push Not at hc
      rw [zero n hc]
      positivity
  · rw [sum_eq_zero]
    · exact Nat.cast_nonneg _
    · intro k hk
      refine zero k fun c hc e => hP ⟨(c, k), ?_⟩
      simp only [P, mem_filter, mem_product]
      exact ⟨⟨by rw [mem_range]; omega, hk⟩, (col k c e).1⟩

section
variable {M : ℕ} (f : ℕ → ℕ → ℕ → ℕ)

/-- Ladders with the step `δ` collect at most `s` in all rows together. -/
def Bound (M : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (δ : ℝ) (s : ℕ) : Prop :=
  ∃ R : ℕ → ℕ, (∀ q < M, ∀ p : ℝ, ∑ k ∈ range (M + 1), ins M (fun c => (f q k c : ℝ)) (⌈p - k * δ⌉ - 1) ≤ R q) ∧
    ∑ q ∈ range M, R q ≤ s

theorem gap_ok {A : Array ℕ} (hA : ∀ q < M, ∀ k < M + 1, ∀ c < M, A.getD ((q * (M + 1) + k) * M + c) 0 = f q k c)
    {a b a' b' : ℕ} {β : ℝ} (hβ : 0 < β) (h1 : a' * b = a * b' + 1) (h2 : M < b + b')
    (hb : 0 < b) (hb' : 0 < b') (l : (a : ℝ) ≤ β * b) (r : β * b' ≤ a') :
    Bound M f β (rows M A (b + b') (a + a')) ∧ Bound M f (1 / β) (rows M A (a + a') (b + b')) := by
  have pa : 0 < a' := by
    by_contra h
    have : a' = 0 := by omega
    subst this; omega
  constructor
  · refine ⟨fun q => rowMax M A (b + b') (a + a') q, fun q hq p => ?_, by unfold rows; rw [sumTo_eq]⟩
    have := row_ok (α := 1) (δ := β) (u := b + b') (v := a + a') one_pos (hA q hq) (by
      intro i hi k hk i' hi' k' hk' h
      have := mediant (x := (k' : ℤ) - k) (y := (i' : ℤ) - i) h1 h2 hb hb' (by omega) (by omega) l r
        (by push_cast; linarith)
      zify
      push_cast at this
      linarith) p
    simpa only [div_one] using this
  · refine ⟨fun q => rowMax M A (a + a') (b + b') q, fun q hq p => ?_, by unfold rows; rw [sumTo_eq]⟩
    exact row_ok (α := β) (δ := 1) (u := a + a') (v := b + b') hβ (hA q hq) (by
      intro i hi k hk i' hi' k' hk' h
      have := mediant (x := (i' : ℤ) - i) (y := (k' : ℤ) - k) h1 h2 hb hb' (by omega) (by omega) l r
        (by push_cast; linarith)
      zify
      push_cast at this
      linarith) p

theorem Bound.mono {δ : ℝ} {s s' : ℕ} (h : Bound M f δ s) (hs : s ≤ s') : Bound M f δ s' := by
  obtain ⟨R, h1, h2⟩ := h; exact ⟨R, h1, h2.trans hs⟩

theorem farey_ok {A : Array ℕ} (hA : ∀ q < M, ∀ k < M + 1, ∀ c < M, A.getD ((q * (M + 1) + k) * M + c) 0 = f q k c)
    {E : ℕ} (n : ℕ) : ∀ {a b a' b' s : ℕ}, farey M A E n a b a' b' s = true →
    (∀ β : ℝ, 0 < β → β * b ≤ a → Bound M f β s) → ∀ β₁ β₂ : ℝ, 0 < β₂ → β₂ ≤ β₁ → β₁ ≤ 1 → (a : ℝ) ≤ β₁ * b →
    ∃ s₁ s₂ s₃, Bound M f (1 / β₁) s₁ ∧ Bound M f β₁ s₂ ∧ Bound M f β₂ s₃ ∧ s₁ + s₂ + s₃ ≤ E := by
  induction n with
  | zero => intro a b a' b' s h; simp [farey] at h
  | succ n ih =>
    intro a b a' b' s h hs β₁ β₂ h0 h12 h11 hl
    unfold farey at h
    dsimp only at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨c1, c2, c3, c4, c5⟩, h⟩ := h
    have low : ∀ β : ℝ, 0 < β → β * b' ≤ a' → Bound M f β (max s (rows M A (b + b') (a + a'))) := by
      intro β hβ hr
      rcases le_total (β * b) a with g | g
      · exact (hs β hβ g).mono f (le_max_left _ _)
      · exact (gap_ok f hA hβ c1 c2 c3 c4 g hr).1.mono f (le_max_right _ _)
    rcases le_or_gt (β₁ * b') a' with hr | hr
    · have g := gap_ok f hA (h0.trans_le h12) c1 c2 c3 c4 hl hr
      exact ⟨_, _, _, g.2, g.1, low β₂ h0 ((mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg _)).trans hr), c5⟩
    · rw [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exfalso
        have : (b' : ℝ) ≤ a' := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_right h11 (Nat.cast_nonneg (α := ℝ) b')
        linarith
      · exact ih h low β₁ β₂ h0 h12 h11 hr.le
end

/-! ## Ladders with steps of at most, or at least, one column -/

/-- The state of the column `g`. -/
def st (M : ℕ) (g : ℤ) : ℕ := if g < 0 then 0 else if g < M then g.toNat + 1 else M + 1

theorem st_lt (M : ℕ) (g : ℤ) : st M g < M + 2 := by unfold st; split_ifs <;> omega

theorem ins_eq (M : ℕ) (val : ℕ → ℕ → ℕ) (k : ℕ) (g : ℤ) :
    ins M (fun c => (val k c : ℝ)) g = state M val k (st M g) := by
  unfold ins state st
  by_cases h0 : g < 0
  · rw [ite_eq_right (by omega), ite_eq_left h0, ite_eq_right (by omega), Nat.cast_zero]
  · by_cases h1 : g < M
    · rw [ite_eq_left ⟨by omega, h1⟩, ite_eq_right h0, ite_eq_left h1, ite_eq_left (by omega), Nat.add_sub_cancel]
    · rw [ite_eq_right (by omega), ite_eq_right h0, ite_eq_right h1, ite_eq_right (by omega), Nat.cast_zero]

theorem slowVec_ok (M : ℕ) (val : ℕ → ℕ → ℕ) (g : ℕ → ℤ) (hg : ∀ k, g (k + 1) ≤ g k ∧ g k ≤ g (k + 1) + 1) (n : ℕ)
    (hn : n ≤ M + 1) : ∑ k ∈ range n, state M val (M + 1 - n + k) (st M (g (M + 1 - n + k))) ≤
      (slowVec M val n).getD (st M (g (M + 1 - n))) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    unfold slowVec
    dsimp only
    rw [memo_get _ (st_lt M _), sum_range_succ', add_comm]
    have e : ∀ k, M + 1 - (n + 1) + (k + 1) = M + 1 - n + k := by intro k; omega
    simp only [e, add_zero]
    rw [show M + 1 - (n + 1) = M - n by omega]
    refine Nat.add_le_add_left (ih.trans ?_) _
    have hs := hg (M - n)
    rw [show M - n + 1 = M + 1 - n by omega] at hs
    generalize g (M + 1 - n) = u at *
    generalize g (M - n) = v at *
    have : st M u = st M v ∨ st M u = st M v - 1 := by unfold st; split_ifs <;> omega
    rcases this with h | h <;> rw [h]
    · exact le_max_left _ _
    · exact le_max_right _ _

theorem fastVec_ok (M : ℕ) (val : ℕ → ℕ → ℕ) (g : ℕ → ℤ) (hg : ∀ k, g (k + 1) + 1 ≤ g k) (n : ℕ)
    (hn : n ≤ M + 1) : ∑ k ∈ range n, state M val (M + 1 - n + k) (st M (g (M + 1 - n + k))) ≤
      (fastVec M val n).getD (st M (g (M + 1 - n))) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    unfold fastVec
    dsimp only
    rw [memo_get _ (st_lt M _), sum_range_succ', add_comm]
    have e : ∀ k, M + 1 - (n + 1) + (k + 1) = M + 1 - n + k := by intro k; omega
    simp only [e, add_zero]
    rw [show M + 1 - (n + 1) = M - n by omega]
    refine Nat.add_le_add_left (ih.trans ?_) _
    have hs := hg (M - n)
    rw [show M - n + 1 = M + 1 - n by omega] at hs
    generalize g (M + 1 - n) = u at *
    generalize g (M - n) = v at *
    have : st M u < st M v ∨ (st M u = st M v ∧ (st M v = 0 ∨ st M v = M + 1)) := by unfold st; split_ifs <;> omega
    rcases this with h | ⟨h, h'⟩
    · exact (le_maxTo (fun u => (fastVec M val n).getD u 0) h).trans (le_max_left _ _)
    · rw [ite_eq_left h', h]; exact le_max_right _ _

theorem slowMax_ok (M : ℕ) (val : ℕ → ℕ → ℕ) (g : ℕ → ℤ) (hg : ∀ k, g (k + 1) ≤ g k ∧ g k ≤ g (k + 1) + 1) :
    ∑ k ∈ range (M + 1), ins M (fun c => (val k c : ℝ)) (g k) ≤ slowMax M val := by
  have h := slowVec_ok M val g hg (M + 1) le_rfl
  simp only [Nat.sub_self, zero_add] at h
  have := h.trans (le_maxTo (fun s => (slowVec M val (M + 1)).getD s 0) (st_lt M (g 0)))
  simp only [ins_eq]
  unfold slowMax
  exact_mod_cast this

theorem fastMax_ok (M : ℕ) (val : ℕ → ℕ → ℕ) (g : ℕ → ℤ) (hg : ∀ k, g (k + 1) + 1 ≤ g k) :
    ∑ k ∈ range (M + 1), ins M (fun c => (val k c : ℝ)) (g k) ≤ fastMax M val := by
  have h := fastVec_ok M val g hg (M + 1) le_rfl
  simp only [Nat.sub_self, zero_add] at h
  have := h.trans (le_maxTo (fun s => (fastVec M val (M + 1)).getD s 0) (st_lt M (g 0)))
  simp only [ins_eq]
  unfold fastMax
  exact_mod_cast this

/-! ## The ends of the half-planes -/

variable {m : ℕ} {c₁ c₂ c t : ℝ}

theorem En_div (hm : 0 < m) (h1 : 0 < c₁) (k : ℕ) (y : ℝ) :
    En m c₁ c₂ c t k y / m = En m c₁ c₂ c t 0 y / m - k * (c / c₁) := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold En; push_cast; field_simp; ring

theorem slow_step (hm : 0 < m) (h1 : 0 < c₁) (hc : 0 < c) (h : c ≤ c₁) (y : ℝ) (k : ℕ) :
    colm m (En m c₁ c₂ c t (k + 1) y) ≤ colm m (En m c₁ c₂ c t k y) ∧
    colm m (En m c₁ c₂ c t k y) ≤ colm m (En m c₁ c₂ c t (k + 1) y) + 1 := by
  have e1 := En_div (c₂ := c₂) (c := c) (t := t) hm h1 k y
  have e2 := En_div (c₂ := c₂) (c := c) (t := t) hm h1 (k + 1) y
  have d0 : 0 < c / c₁ := div_pos hc h1
  have d1 : c / c₁ ≤ 1 := (div_le_one h1).2 h
  push_cast at e2
  unfold colm
  have a1 := Int.ceil_le_ceil (show En m c₁ c₂ c t (k + 1) y / m ≤ En m c₁ c₂ c t k y / m by linarith)
  have a2 := Int.ceil_le_ceil (show En m c₁ c₂ c t k y / m ≤ En m c₁ c₂ c t (k + 1) y / m + 1 by linarith)
  rw [Int.ceil_add_one] at a2
  omega

theorem fast_step (hm : 0 < m) (h1 : 0 < c₁) (h : c₁ ≤ c) (y : ℝ) (k : ℕ) :
    colm m (En m c₁ c₂ c t (k + 1) y) + 1 ≤ colm m (En m c₁ c₂ c t k y) := by
  have e1 := En_div (c₂ := c₂) (c := c) (t := t) hm h1 k y
  have e2 := En_div (c₂ := c₂) (c := c) (t := t) hm h1 (k + 1) y
  have d1 : 1 ≤ c / c₁ := (one_le_div h1).2 h
  push_cast at e2
  unfold colm
  have a2 := Int.ceil_le_ceil (show En m c₁ c₂ c t (k + 1) y / m + 1 ≤ En m c₁ c₂ c t k y / m by linarith)
  rw [Int.ceil_add_one] at a2
  omega

/-! ## Our weights -/

variable (T : Table)

theorem jump_W (p q k : ℕ) : jump T.W p q k = (T.w p q k : ℝ) - T.below p q k := by
  unfold jump Table.W Table.below; split_ifs <;> simp

theorem abs_cast (x y : ℕ) : |(x : ℝ) - y| = ((x - y + (y - x) : ℕ) : ℝ) := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (x : ℝ) ≤ y := by exact_mod_cast h
      linarith)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (y : ℝ) ≤ x := by exact_mod_cast h
      linarith)]

theorem aj_W (p q k : ℕ) : |jump T.W p q k| = (T.aj q k p : ℝ) := by
  rw [jump_W, abs_cast]; rfl

theorem sub_max (x y : ℕ) : ((x - y : ℕ) : ℝ) = max ((x : ℝ) - y) 0 := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by
      have : (x : ℝ) ≤ y := by exact_mod_cast h
      linarith), Nat.cast_zero]
  · rw [Nat.cast_sub h, max_eq_left (by
      have : (y : ℝ) ≤ x := by exact_mod_cast h
      linarith)]

theorem pjump_W (p j k : ℕ) : pjump T.W p j k = (T.prev p j k : ℝ) - T.prevBelow p j k := by
  unfold pjump Table.prev Table.prevBelow; split_ifs
  · simp
  · exact jump_W T p (j - 1) k

theorem kk_zero (j k p : ℕ) : kk T.W 0 j k p = (T.k1 j k p : ℝ) := by
  unfold kk Table.k1
  rw [ite_eq_left rfl, Nat.cast_max, sub_max, sub_max, jump_W, pjump_W, neg_sub]
  rw [max_max_max_comm, max_self]

theorem kk_one (j k p : ℕ) : kk T.W 1 j k p = (T.k2 j k p : ℝ) := by
  unfold kk Table.k2
  rw [ite_eq_right one_ne_zero, Nat.cast_max, sub_max, sub_max, jump_W, pjump_W, neg_sub]
  rw [max_max_max_comm, max_self]

theorem hh_ok (i q k : ℕ) (hq : q < T.M) :
    jump T.W i q k - (if i = 0 then 0 else jump T.W (i - 1) q k) ≤ (T.hh i k : ℝ) := by
  have h := le_maxTo (fun j => (T.w i j k + (if i = 0 then 0 else T.below (i - 1) j k))
    - (T.below i j k + (if i = 0 then 0 else T.w (i - 1) j k))) hq
  have h' : (((T.w i q k + (if i = 0 then 0 else T.below (i - 1) q k))
    - (T.below i q k + (if i = 0 then 0 else T.w (i - 1) q k)) : ℕ) : ℝ) ≤ T.hh i k := by exact_mod_cast h
  refine le_trans ?_ h'
  rw [sub_max]
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  rw [jump_W, jump_W]
  split_ifs <;> push_cast <;> ring

theorem ajs_get (q : ℕ) (hq : q < T.M) (k : ℕ) (hk : k < T.M + 1) (c : ℕ) (hc : c < T.M) :
    T.ajs.getD ((q * (T.M + 1) + k) * T.M + c) 0 = T.aj q k c := by
  unfold Table.ajs
  have h1 : q * (T.M + 1) + k < T.M * (T.M + 1) := by
    calc q * (T.M + 1) + k < q * (T.M + 1) + (T.M + 1) := by omega
      _ = (q + 1) * (T.M + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hq
  have h2 : (q * (T.M + 1) + k) * T.M + c < T.M * (T.M + 1) * T.M := by
    calc (q * (T.M + 1) + k) * T.M + c < (q * (T.M + 1) + k) * T.M + T.M := by omega
      _ = (q * (T.M + 1) + k + 1) * T.M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  rw [memo_get _ h2]
  have e1 : ((q * (T.M + 1) + k) * T.M + c) / T.M = q * (T.M + 1) + k := block_div hc
  have e2 : ((q * (T.M + 1) + k) * T.M + c) % T.M = c := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have e3 : (q * (T.M + 1) + k) / (T.M + 1) = q := block_div hk
  have e4 : (q * (T.M + 1) + k) % (T.M + 1) = k := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  rw [e1, e2, e3, e4]

/-- What the check of the error terms gives for the three kinds of corners. -/
theorem rounding_ok {E Z : ℕ} (h : T.rounding E Z = true) :
    (∀ β₁ β₂ : ℝ, 0 < β₂ → β₂ ≤ β₁ → β₁ ≤ 1 → ∃ s₁ s₂ s₃, Bound T.M T.aj (1 / β₁) s₁ ∧ Bound T.M T.aj β₁ s₂ ∧
      Bound T.M T.aj β₂ s₃ ∧ s₁ + s₂ + s₃ ≤ E) ∧ 4 * (T.kFast + 2 * T.kSlow) + 3 * T.hSum ≤ 4 * Z := by
  unfold Table.rounding at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨fun β₁ β₂ h0 h12 h11 => ?_, h.2⟩
  refine farey_ok T.aj (ajs_get T) _ h.1 ?_ β₁ β₂ h0 h12 h11 (by push_cast; nlinarith)
  intro β hβ hh
  push_cast at hh
  linarith

end Cube
