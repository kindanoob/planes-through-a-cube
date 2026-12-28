import PlanesThroughCube.Count
import CubeCheck.Box

/-!
# The box search is correct

If `run` returns `true`, the inequality holds for every real plane of the box.
-/
open Finset
namespace Cube

/-- `2 ∫₀¹ (q - a s)⁺ ds`, written without the integral. -/
noncomputable def psi (q a : ℝ) : ℝ := (sq q - sq (q - a)) / a

theorem psi_neg {q a : ℝ} (ha : 0 < a) (h : q ≤ 0) : psi q a = 0 := by
  unfold psi; rw [sq_neg h, sq_neg (by linarith)]; simp

theorem psi_pos {q a : ℝ} (ha : 0 < a) (h : a ≤ q) : psi q a = 2 * q - a := by
  unfold psi; rw [sq_pos (by linarith), sq_pos (by linarith)]; field_simp; ring

theorem psi_mid {q a : ℝ} (h0 : 0 ≤ q) (h : q ≤ a) : psi q a = q ^ 2 / a := by
  unfold psi; rw [sq_pos h0, sq_neg (by linarith), sub_zero]

theorem psi_scale (q a : ℝ) {c : ℝ} (hc : 0 < c) : psi (c * q) (c * a) = c * psi q a := by
  unfold psi
  rw [← mul_sub, sq_mul _ hc, sq_mul _ hc, ← mul_sub, pow_two, mul_assoc, mul_div_mul_left _ _ hc.ne',
    mul_div_assoc]

theorem psi_ge {q a u : ℝ} (ha : 0 < a) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 2 * u * q - u ^ 2 * a ≤ psi q a := by
  rcases le_total q 0 with h | h
  · rw [psi_neg ha h]; nlinarith [mul_nonneg h0 (neg_nonneg.2 h), mul_nonneg (sq_nonneg u) ha.le]
  · rcases le_total a q with h' | h'
    · rw [psi_pos ha h']
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h'),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) ha.le]
    · rw [psi_mid h h', le_div_iff₀ ha]; nlinarith [sq_nonneg (q - u * a)]

theorem psi_eq (q : ℝ) {a : ℝ} (ha : 0 < a) : ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ psi q a = 2 * u * q - u ^ 2 * a := by
  rcases le_total q 0 with h | h
  · exact ⟨0, le_rfl, zero_le_one, by rw [psi_neg ha h]; ring⟩
  · rcases le_total a q with h' | h'
    · exact ⟨1, zero_le_one, le_rfl, by rw [psi_pos ha h']; ring⟩
    · exact ⟨q / a, div_nonneg h ha.le, (div_le_one ha).2 h', by
        rw [psi_mid h h']; field_simp; ring⟩

theorem top_ge (q a : ℤ) (ha : 0 ≤ a) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    1048576 * (2 * u * q - u ^ 2 * a) ≤ (top q a : ℝ) := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  unfold top
  split_ifs with h h'
  · have : (q : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast
    nlinarith [mul_nonneg h0 (neg_nonneg.2 this), mul_nonneg (sq_nonneg u) ha']
  · have : (a : ℝ) ≤ q := by exact_mod_cast h'
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 this),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) ha']
  · push Not at h h'
    have hp : 0 < a := h.trans h'
    have hp' : (0 : ℝ) < a := by exact_mod_cast hp
    have e := Int.ediv_mul_le (-(q * q * 1048576)) hp.ne'
    have e' : ((-(q * q * 1048576) / a : ℤ) : ℝ) * a ≤ -(q * q * 1048576) := by exact_mod_cast e
    push_cast
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hp'
    nlinarith [sq_nonneg ((q : ℝ) - u * a)]

theorem slope_mem (q a : ℤ) : 0 ≤ slope q a ∧ slope q a ≤ 1024 := by
  unfold slope
  split_ifs with h h'
  · omega
  · omega
  · push Not at h h'
    have hp : 0 < a := h.trans h'
    exact ⟨Int.ediv_nonneg (by omega) hp.le, Int.ediv_le_of_le_mul hp (by nlinarith)⟩

theorem linear_corner {x y x0 y0 r s c d : ℝ} (hx : |x - x0| ≤ r) (hy : |y - y0| ≤ s) :
    ∃ x' y', (x' = x0 - r ∨ x' = x0 + r) ∧ (y' = y0 - s ∨ y' = y0 + s) ∧ c * x + d * y ≤ c * x' + d * y' := by
  rw [abs_le] at hx hy
  rcases le_total 0 c with hc | hc <;> rcases le_total 0 d with hd | hd
  · exact ⟨x0 + r, y0 + s, Or.inr rfl, Or.inr rfl, add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) hc) (mul_le_mul_of_nonneg_left (by linarith) hd)⟩
  · exact ⟨x0 + r, y0 - s, Or.inr rfl, Or.inl rfl, add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) hc) (mul_le_mul_of_nonpos_left (by linarith) hd)⟩
  · exact ⟨x0 - r, y0 + s, Or.inl rfl, Or.inr rfl, add_le_add
      (mul_le_mul_of_nonpos_left (by linarith) hc) (mul_le_mul_of_nonneg_left (by linarith) hd)⟩
  · exact ⟨x0 - r, y0 - s, Or.inl rfl, Or.inl rfl, add_le_add
      (mul_le_mul_of_nonpos_left (by linarith) hc) (mul_le_mul_of_nonpos_left (by linarith) hd)⟩

/-- `psi` minus a linear function is largest at a corner. -/
theorem rest_ge {q0 a0 r s l : ℤ} {q a : ℝ} (ha : 0 < a) (hs : s ≤ a0) (hs0 : 0 ≤ s)
    (hq : |q - q0| ≤ r) (haa : |a - a0| ≤ s) :
    1048576 * psi q a - (2048 * l * q - l * l * a) ≤
      (max (max (rest l (q0 - r) (a0 - s)) (rest l (q0 - r) (a0 + s)))
        (max (rest l (q0 + r) (a0 - s)) (rest l (q0 + r) (a0 + s))) : ℤ) := by
  obtain ⟨u, h0, h1, e⟩ := psi_eq q ha
  obtain ⟨x, y, hx, hy, h⟩ := linear_corner (c := 1048576 * (2 * u) - 2048 * l)
    (d := l * l - 1048576 * u ^ 2) hq haa
  have key : ∀ x' y' : ℤ, 0 ≤ y' → (1048576 * (2 * u) - 2048 * l) * (x' : ℝ) +
      (l * l - 1048576 * u ^ 2) * (y' : ℝ) ≤ (rest l x' y' : ℝ) := by
    intro x' y' hy'
    have := top_ge x' y' hy' h0 h1
    unfold rest; push_cast; linarith
  have start : 1048576 * psi q a - (2048 * l * q - l * l * a) ≤ (1048576 * (2 * u) - 2048 * l) * x +
      (l * l - 1048576 * u ^ 2) * y := by rw [e]; linarith
  refine start.trans ?_
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · refine le_trans (by simpa using key (q0 - r) (a0 - s) (by omega)) ?_
    exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  · refine le_trans (by simpa using key (q0 - r) (a0 + s) (by omega)) ?_
    exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
  · refine le_trans (by simpa using key (q0 + r) (a0 - s) (by omega)) ?_
    exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
  · refine le_trans (by simpa using key (q0 + r) (a0 + s) (by omega)) ?_
    exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)

/-- The value of a linear bound at the shift `(x,y,z)`. -/
def Lin.at (v : Lin) (x y z : ℝ) : ℝ := v.c + v.a * x + v.b * y + v.t * z

/-- One term of the sum, in units of `2^-18`. -/
noncomputable def termP (α β τ : ℝ) (e : Term) : ℝ :=
  e.d * psi (8 * τ - e.i * α - e.j * β - e.k * 262144) α

theorem add_ok {a b t ra rb rt : ℤ} {α β τ : ℝ} (h0 : 0 < α) (hra : ra ≤ a)
    (ha : |α - a| ≤ ra) (hb : |β - b| ≤ rb) (ht : |τ - t| ≤ rt) (v : Lin) (e : Term)
    (hi : 0 ≤ e.i) (hj : 0 ≤ e.j) :
    1048576 * termP α β τ e + v.at (α - a) (β - b) (τ - t) ≤
      (add a b t ra rb rt v e).at (α - a) (β - b) (τ - t) := by
  have hr0 : 0 ≤ ra := by have := (abs_nonneg _).trans ha; exact_mod_cast this
  have hi' : (0 : ℝ) ≤ e.i := by exact_mod_cast hi
  have hj' : (0 : ℝ) ≤ e.j := by exact_mod_cast hj
  have hq : |(8 * τ - e.i * α - e.j * β - e.k * 262144) -
      ((8 * t - e.i * a - e.j * b - e.k * 262144 : ℤ) : ℝ)| ≤ ((8 * rt + e.i * ra + e.j * rb : ℤ) : ℝ) := by
    rw [abs_le] at *
    have i1 := mul_le_mul_of_nonneg_left ha.1 hi'
    have i2 := mul_le_mul_of_nonneg_left ha.2 hi'
    have j1 := mul_le_mul_of_nonneg_left hb.1 hj'
    have j2 := mul_le_mul_of_nonneg_left hb.2 hj'
    push_cast
    constructor <;> linarith
  unfold add termP Lin.at
  dsimp only
  generalize hl : slope _ _ = l
  have hlm := slope_mem (8 * t - e.i * a - e.j * b - e.k * 262144) a
  rw [hl] at hlm
  by_cases hd : e.d ≤ 0
  · rw [ite_eq_left hd]
    have hd' : (e.d : ℝ) ≤ 0 := by exact_mod_cast hd
    have g0 : (0 : ℝ) ≤ l := by exact_mod_cast hlm.1
    have g1 : (l : ℝ) ≤ 1024 := by exact_mod_cast hlm.2
    have := psi_ge (q := 8 * τ - e.i * α - e.j * β - e.k * 262144) (u := l / 1024) h0 (by positivity)
      (by rw [div_le_one (by norm_num)]; exact g1)
    have := mul_le_mul_of_nonpos_left this hd'
    push_cast
    linarith
  · rw [ite_eq_right hd]
    push Not at hd
    have hd' : (0 : ℝ) ≤ e.d := by exact_mod_cast hd.le
    have := mul_le_mul_of_nonneg_left (rest_ge (l := l) h0 hra hr0 hq ha) hd'
    generalize (max (max (rest _ _ _) _) _ : ℤ) = R at this ⊢
    push_cast at this ⊢
    linarith

theorem fold_ok {a b t ra rb rt : ℤ} {α β τ : ℝ} (h0 : 0 < α) (hra : ra ≤ a)
    (ha : |α - a| ≤ ra) (hb : |β - b| ≤ rb) (ht : |τ - t| ≤ rt) (l : List Term)
    (hl : ∀ e ∈ l, 0 ≤ e.i ∧ 0 ≤ e.j) (v : Lin) :
    1048576 * (l.map (termP α β τ)).sum + v.at (α - a) (β - b) (τ - t) ≤
      (l.foldl (add a b t ra rb rt) v).at (α - a) (β - b) (τ - t) := by
  induction l generalizing v with
  | nil => simp
  | cons e l ih =>
    have h1 := hl e (by simp)
    have h2 := ih (fun e' he' => hl e' (by simp [he'])) (add a b t ra rb rt v e)
    have h3 := add_ok h0 hra ha hb ht v e h1.1 h1.2
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    linarith

theorem terms_nonneg : ∀ e ∈ terms, 0 ≤ e.i ∧ 0 ≤ e.j := by
  intro e he
  unfold terms allTerms at he
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at he
  obtain ⟨⟨i, -, j, -, k, -, rfl⟩, -⟩ := he
  exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩

/-- The claim for one plane, in units of `2^-18`. -/
def Claim (α β τ : ℝ) : Prop :=
  233 * (262144 + α + β) * (terms.map (termP α β τ)).sum ≤ 100 * 313375792 * 262144 * β

theorem abs_mul_bound {x y r : ℝ} (h : |y| ≤ r) : x * y ≤ |x| * r :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))

theorem holds_ok {a b t ra rb rt : ℤ} {α β τ : ℝ} (h : holds a b t ra rb rt = true) (h0 : 0 < α)
    (hb0 : 0 < β) (ha : |α - a| ≤ ra) (hb : |β - b| ≤ rb) (ht : |τ - t| ≤ rt) : Claim α β τ := by
  unfold holds at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  obtain ⟨hra, h⟩ := h
  have f := fold_ok h0 hra ha hb ht terms terms_nonneg ⟨0, 0, 0, 0⟩
  generalize terms.foldl (add a b t ra rb rt) ⟨0, 0, 0, 0⟩ = v at h f
  unfold Claim
  generalize (terms.map (termP α β τ)).sum = N at f ⊢
  have h' : (((233 * ((262144 + a + b) * v.c) - (100 * 313375792 * 262144 * 1048576) * b
    + 233 * ((262144 + a + b) * v.t).natAbs * rt + 233 * ((262144 + a + b) * v.a + v.c).natAbs * ra
    + (233 * ((262144 + a + b) * v.b + v.c) - (100 * 313375792 * 262144 * 1048576)).natAbs * rb
    + 233 * (ra + rb) * (v.t.natAbs * rt + v.a.natAbs * ra + v.b.natAbs * rb) : ℤ)) : ℝ) ≤ 0 := by
    exact_mod_cast h
  simp only [Int.natCast_natAbs, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_abs, Int.cast_ofNat] at h'
  unfold Lin.at at f
  simp only [Int.cast_zero, zero_mul, add_zero] at f
  generalize hx : α - a = x at *
  generalize hy : β - b = y at *
  generalize hz : τ - t = z at *
  have eα : α = a + x := by linarith
  have eβ : β = b + y := by linarith
  have hs : 0 < 262144 + α + β := by linarith
  have f' := mul_le_mul_of_nonneg_left f hs.le
  have p1 := abs_mul_bound (x := (262144 + a + b : ℝ) * v.t) ht
  have p2 := abs_mul_bound (x := (262144 + a + b : ℝ) * v.a + v.c) ha
  have p3 := abs_mul_bound (x := 233 * ((262144 + a + b : ℝ) * v.b + v.c) -
    (100 * 313375792 * 262144 * 1048576)) hb
  have q1 := abs_mul_bound (x := (v.t : ℝ)) ht
  have q2 := abs_mul_bound (x := (v.a : ℝ)) ha
  have q3 := abs_mul_bound (x := (v.b : ℝ)) hb
  have p4 : (x + y) * (v.t * z + v.a * x + v.b * y) ≤
      (ra + rb) * (|(v.t : ℝ)| * rt + |(v.a : ℝ)| * ra + |(v.b : ℝ)| * rb) := by
    have s1 : |x + y| ≤ (ra : ℝ) + rb := (abs_add_le _ _).trans (add_le_add ha hb)
    have s2 : |v.t * z + v.a * x + v.b * y| ≤
        |(v.t : ℝ)| * rt + |(v.a : ℝ)| * ra + |(v.b : ℝ)| * rb := by
      refine (abs_add_three _ _ _).trans ?_
      simp only [abs_mul]
      gcongr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul s1 s2 (abs_nonneg _) ((abs_nonneg _).trans s1)
  rw [eα, eβ] at f' ⊢
  nlinarith

/-- Two halves cover an interval. -/
theorem half {x : ℝ} {c r : ℤ} (h : |x - c| ≤ r) :
    |x - ((c - (r + 1) / 2 : ℤ) : ℝ)| ≤ (((r + 1) / 2 : ℤ) : ℝ) ∨
    |x - ((c + (r + 1) / 2 : ℤ) : ℝ)| ≤ (((r + 1) / 2 : ℤ) : ℝ) := by
  have h2 : (r : ℝ) ≤ 2 * (((r + 1) / 2 : ℤ) : ℝ) := by
    have : r ≤ 2 * ((r + 1) / 2) := by omega
    exact_mod_cast this
  generalize (r + 1) / 2 = s at *
  rw [abs_le] at h
  push_cast
  rcases le_total x c with hc | hc
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

theorem run_ok (f : ℕ) : ∀ {a b t ra rb rt : ℤ}, run f a b t ra rb rt = true → ∀ {α β τ : ℝ},
    0 < α → α ≤ β → 262144 ≤ 8 * (α + β) → τ ≤ 262144 + α + β →
    |α - a| ≤ ra → |β - b| ≤ rb → |τ - t| ≤ rt → Claim α β τ := by
  induction f with
  | zero => intro a b t ra rb rt h; simp [run] at h
  | succ f ih =>
    intro a b t ra rb rt h α β τ h0 hab hs hτ ha hb ht
    unfold run at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exfalso
      unfold outside at h
      rw [decide_eq_true_eq] at h
      rw [abs_le] at ha hb ht
      rcases h with h | h | h
      · have : (b : ℝ) + rb < a - ra := by exact_mod_cast h
        linarith
      · have : 8 * ((a : ℝ) + ra + b + rb) < 262144 := by exact_mod_cast h
        linarith
      · have : 262144 + (a : ℝ) + ra + b + rb < t - rt := by exact_mod_cast h
        linarith
    · exact holds_ok h h0 (h0.trans_le hab) ha hb ht
    · split_ifs at h with c1 c2 <;> dsimp only at h <;> rw [Bool.and_eq_true] at h
      · rcases half ht with g | g
        · exact ih h.1 h0 hab hs hτ ha hb g
        · exact ih h.2 h0 hab hs hτ ha hb g
      · rcases half ha with g | g
        · exact ih h.1 h0 hab hs hτ g hb ht
        · exact ih h.2 h0 hab hs hτ g hb ht
      · rcases half hb with g | g
        · exact ih h.1 h0 hab hs hτ ha g ht
        · exact ih h.2 h0 hab hs hτ ha g ht

/-! ## Back to the usual units -/

/-- The weighted sum for the plane `(a,b)` with height `s/8`: `64 b/(1+a+b) · 2 G`. -/
noncomputable def Nk (a b s : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range 8, ∑ j ∈ range 9, (dd i j k : ℝ) * psi (s - i * a - j * b - k) a

noncomputable def NN (a b s : ℝ) : ℝ := ∑ k ∈ range 9, Nk a b s k

theorem sum_flatMap {α β : Type} (l : List α) (g : α → List β) (h : β → ℝ) :
    ((l.flatMap g).map h).sum = (l.map fun x => ((g x).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

theorem sum_listRange (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, sum_range_succ]; simp [ih]

theorem sum_filter (l : List Term) (α β τ : ℝ) :
    ((l.filter fun t => t.d != 0).map (termP α β τ)).sum = (l.map (termP α β τ)).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    by_cases h : e.d = 0
    · simp [h, ih, termP]
    · simp [h, ih]

theorem sum_terms (a b s : ℝ) :
    (terms.map (termP (262144 * a) (262144 * b) (262144 * (s / 8)))).sum = 262144 * NN a b s := by
  unfold terms
  rw [sum_filter]
  unfold allTerms NN Nk
  rw [sum_flatMap, sum_listRange, mul_sum]
  simp only [sum_flatMap, sum_listRange, List.map_map]
  have : ∀ i j k : ℕ, termP (262144 * a) (262144 * b) (262144 * (s / 8)) ⟨i, j, k, dd i j k⟩ =
      262144 * ((dd i j k : ℝ) * psi (s - i * a - j * b - k) a) := by
    intro i j k
    unfold termP
    dsimp only
    rw [show 8 * (262144 * (s / 8)) - ((i : ℤ) : ℝ) * (262144 * a) - ((j : ℤ) : ℝ) * (262144 * b) -
      ((k : ℤ) : ℝ) * 262144 = 262144 * (s - i * a - j * b - k) by push_cast; ring,
      psi_scale _ _ (by norm_num)]
    ring
  simp only [Function.comp_def, this]
  simp only [← mul_sum]
  refine congrArg (fun x : ℝ => 262144 * x) ?_
  rw [sum_comm (s := range 9) (t := range 8)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem box_real (hrun : runAll () = true) {a b s : ℝ} (h0 : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h8 : 1 ≤ 8 * (a + b)) (hs0 : 0 ≤ s) (hs : s ≤ 8 * (1 + a + b)) :
    233 * (1 + a + b) * NN a b s ≤ 100 * 313375792 * b := by
  have := run_ok 60 hrun (α := 262144 * a) (β := 262144 * b) (τ := 262144 * (s / 8)) (by linarith)
    (by linarith) (by linarith) (by linarith) (by rw [abs_le]; push_cast; constructor <;> linarith)
    (by rw [abs_le]; push_cast; constructor <;> linarith)
    (by rw [abs_le]; push_cast; constructor <;> linarith)
  unfold Claim at this
  rw [sum_terms] at this
  nlinarith

end Cube
