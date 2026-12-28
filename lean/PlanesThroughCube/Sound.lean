import PlanesThroughCube.Count
import PlanesThroughCube.Tables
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

theorem psi_mirror (q : ℝ) {a : ℝ} (ha : 0 < a) : psi q a = 2 * q - a + psi (a - q) a := by
  rcases le_total q 0 with h | h
  · rw [psi_neg ha h, psi_pos ha (by linarith)]; ring
  · rcases le_total a q with h' | h'
    · rw [psi_pos ha h', psi_neg ha (by linarith)]; ring
    · rw [psi_mid h h', psi_mid (by linarith) (by linarith)]; field_simp; ring

theorem psi_le_sq (q : ℝ) {a : ℝ} (ha : 0 < a) : psi q a ≤ q ^ 2 / a := by
  rcases le_total q 0 with h | h
  · rw [psi_neg ha h]; positivity
  · rcases le_total a q with h' | h'
    · rw [psi_pos ha h', le_div_iff₀ ha]; nlinarith [sq_nonneg (q - a)]
    · rw [psi_mid h h']

/-- `psi q a` grows with `q` and is at most `Q²/A` for `q ≤ Q`, `A ≤ a`, and at most `2Q - A` for `A ≤ Q`. -/
theorem psi_le_mid {q a Q A : ℝ} (hA : 0 < A) (ha : A ≤ a) (hq : q ≤ Q) : psi q a ≤ Q ^ 2 / A := by
  have ha0 := hA.trans_le ha
  rcases le_total q 0 with h | h
  · rw [psi_neg ha0 h]; positivity
  · exact (psi_le_sq q ha0).trans (div_le_div₀ (by positivity) (by nlinarith) hA ha)

theorem psi_le_lin {q a Q A : ℝ} (ha0 : 0 < a) (ha : A ≤ a) (hq : q ≤ Q) (hQ : A ≤ Q) (h0 : 0 ≤ Q) :
    psi q a ≤ 2 * Q - A := by
  rcases le_total q 0 with h | h
  · rw [psi_neg ha0 h]; linarith
  · rcases le_total a q with h' | h'
    · rw [psi_pos ha0 h']; linarith
    · rw [psi_mid h h', div_le_iff₀ ha0]
      have : q ^ 2 ≤ q * a := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right (show q ≤ 2 * Q - A by linarith) ha0.le]

theorem le_cdiv {x y : ℕ} (hy : 0 < y) : (x : ℝ) / y ≤ cdiv x y := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ hy']
  have h : x ≤ cdiv x y * y := by
    unfold cdiv
    have h1 := Nat.div_add_mod (x + y - 1) y
    have h2 := Nat.mod_lt (x + y - 1) hy
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast h

theorem slope_ok (a lo x y : ℕ) :
    slope a lo x y ≤ hh ∧ (slope a lo x y = 0 ∨ slope a lo x y = hh ∨ 0 < lo) := by
  unfold slope
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact ⟨Nat.zero_le _, Or.inl rfl⟩
  · exact ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨le_rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Nat.zero_le _, Or.inl rfl⟩
  · refine ⟨Nat.div_le_of_le_mul ?_, Or.inr (Or.inr (by omega))⟩
    exact Nat.mul_le_mul_right _ (by omega)

/-- What `rest` is for. -/
theorem rest_ok {lo hi x y r l : ℕ} {q α : ℝ} (h0 : 0 < α) (h1 : (lo : ℝ) ≤ α) (h2 : α ≤ hi)
    (q1 : (x : ℝ) - y - r ≤ q) (q2 : q ≤ x - y + r) (hl : l = 0 ∨ l = hh ∨ 0 < lo) :
    (hh : ℝ) ^ 2 * psi q α ≤ 2 * l * hh * q - l ^ 2 * α + rest lo hi x y r l := by
  have hh0 : (0 : ℝ) < hh := by unfold hh; norm_num
  have hh2 : (0 : ℝ) ≤ (hh : ℝ) ^ 2 := by positivity
  unfold rest
  by_cases l0 : l = 0
  · subst l0
    rw [ite_eq_left rfl]
    dsimp only
    split_ifs with c1 c2
    · have : (x : ℝ) + r ≤ y := by exact_mod_cast c1
      rw [psi_neg h0 (by linarith)]; simp
    · obtain ⟨Q, hQ⟩ : ∃ Q, Q = x + r - y := ⟨_, rfl⟩
      rw [← hQ] at c2 ⊢
      have e : (Q : ℝ) = x + r - y := by rw [hQ, Nat.cast_sub (by omega)]; push_cast; ring
      have c2' : (lo : ℝ) ≤ Q := by exact_mod_cast c2
      have := mul_le_mul_of_nonneg_left (psi_le_lin h0 h1 (show q ≤ Q by linarith) c2' (Nat.cast_nonneg _)) hh2
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      linarith
    · obtain ⟨Q, hQ⟩ : ∃ Q, Q = x + r - y := ⟨_, rfl⟩
      rw [← hQ] at c2 ⊢
      have e : (Q : ℝ) = x + r - y := by rw [hQ, Nat.cast_sub (by omega)]; push_cast; ring
      have lo0 : 0 < lo := by omega
      have := mul_le_mul_of_nonneg_left (psi_le_mid (Nat.cast_pos.2 lo0) h1 (show q ≤ Q by linarith)) hh2
      have := le_cdiv (x := Q * Q * (hh * hh)) lo0
      push_cast at this ⊢
      have e2 : (hh : ℝ) ^ 2 * ((Q : ℝ) ^ 2 / lo) = Q * Q * (hh * hh) / lo := by ring
      linarith
  · rw [ite_eq_right l0]
    by_cases l1 : l = hh
    · subst l1
      rw [ite_eq_left rfl, psi_mirror q h0]
      have goal : ∀ R : ℝ, (hh : ℝ) ^ 2 * psi (α - q) α ≤ R →
          (hh : ℝ) ^ 2 * (2 * q - α + psi (α - q) α) ≤ 2 * hh * hh * q - hh ^ 2 * α + R := by
        intro R h; linarith
      apply goal
      split_ifs with c1 c2
      · have : (y : ℝ) + r + hi ≤ x := by exact_mod_cast c1
        rw [psi_neg h0 (by linarith)]; simp
      · have c2' : (x : ℝ) ≤ y + r := by exact_mod_cast c2
        have k : psi (α - q) α ≤ hi + 2 * (y + r - x) := by
          have := psi_le_lin h0 le_rfl (show α - q ≤ α + (y + r - x) by linarith) (by linarith) (by linarith)
          linarith
        have := mul_le_mul_of_nonneg_left k hh2
        push_cast [Nat.cast_sub c2]
        linarith
      · obtain ⟨Z, hZ⟩ : ∃ Z, Z = y + r + hi - x := ⟨_, rfl⟩
        dsimp only
        rw [← hZ]
        have e : (Z : ℝ) = y + r + hi - x := by rw [hZ, Nat.cast_sub (by omega)]; push_cast; ring
        have hi0 : (0 : ℝ) < hi := h0.trans_le h2
        have hi0' : 0 < hi := by exact_mod_cast hi0
        have c2' : (y : ℝ) + r < x := by exact_mod_cast not_le.1 c2
        have Z0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
        have k : psi (α - q) α ≤ (Z : ℝ) ^ 2 / hi := by
          rcases le_total (α - q) 0 with g | g
          · rw [psi_neg h0 g]; positivity
          · refine (psi_le_sq _ h0).trans ?_
            obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x - y - r := ⟨_, rfl⟩
            have e' : (Z : ℝ) = hi - u := by rw [e, hu]; ring
            have u0 : 0 < u := by linarith
            rw [div_le_div_iff₀ h0 hi0, e']
            have s1 : (α - q) ^ 2 ≤ (α - u) ^ 2 := by
              have : α - q ≤ α - u := by linarith
              nlinarith
            have s2 : (α - u) ^ 2 * hi ≤ (hi - u) ^ 2 * α := by
              have a1 : u ≤ α := by linarith
              have : (hi - u) ^ 2 * α - (α - u) ^ 2 * hi = (hi - α) * (hi * α - u ^ 2) := by ring
              have : 0 ≤ (hi - α) * (hi * α - u ^ 2) := mul_nonneg (by linarith) (by nlinarith)
              linarith
            exact (mul_le_mul_of_nonneg_right s1 hi0.le).trans s2
        have := mul_le_mul_of_nonneg_left k hh2
        have := le_cdiv (x := Z * Z * (hh * hh)) hi0'
        push_cast at this ⊢
        have e2 : (hh : ℝ) ^ 2 * ((Z : ℝ) ^ 2 / hi) = Z * Z * (hh * hh) / hi := by ring
        linarith
    · rw [ite_eq_right l1]
      have lo0 : 0 < lo := by omega
      have lo0' : (0 : ℝ) < lo := by exact_mod_cast lo0
      obtain ⟨z, hz⟩ : ∃ z, z = max ((x + r - y) * hh - l * lo) (l * hi + (y + r) * hh - x * hh) := ⟨_, rfl⟩
      dsimp only
      rw [← hz]
      have z1 : (x + r - y) * hh ≤ z + l * lo := by omega
      have z2 : l * hi + (y + r) * hh ≤ z + x * hh := by omega
      have z1' : ((x : ℝ) + r - y) * hh ≤ z + l * lo := by
        have : (x + r) * hh ≤ z + l * lo + y * hh := by
          calc (x + r) * hh ≤ ((x + r - y) + y) * hh := Nat.mul_le_mul_right _ (by omega)
            _ = (x + r - y) * hh + y * hh := by ring
            _ ≤ _ := by omega
        have : ((x : ℝ) + r) * hh ≤ z + l * lo + y * hh := by exact_mod_cast this
        linarith
      have z2' : (l : ℝ) * hi + (y + r) * hh ≤ z + x * hh := by exact_mod_cast z2
      have l' : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      have a1 := mul_le_mul_of_nonneg_left h1 l'
      have a2 := mul_le_mul_of_nonneg_left h2 l'
      have b1 := mul_le_mul_of_nonneg_right q1 hh0.le
      have b2 := mul_le_mul_of_nonneg_right q2 hh0.le
      have ab : |q * hh - l * α| ≤ z := by rw [abs_le]; constructor <;> linarith
      have sqb : (q * hh - l * α) ^ 2 ≤ (z : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ab 2
      have k := mul_le_mul_of_nonneg_left (psi_le_sq q h0) hh2
      have e : (hh : ℝ) ^ 2 * (q ^ 2 / α) = 2 * l * hh * q - l ^ 2 * α + (q * hh - l * α) ^ 2 / α := by
        field_simp; ring
      have k2 : (q * hh - l * α) ^ 2 / α ≤ (z : ℝ) ^ 2 / lo := div_le_div₀ (by positivity) sqb lo0' h1
      have := le_cdiv (x := z * z) lo0
      push_cast at this
      have e3 : (z : ℝ) ^ 2 / lo = z * z / lo := by ring
      linarith

/-! ## The sums -/

section
variable (M : ℕ) (α β τ : ℝ)

/-- What the sums say about the plane `(α,β,τ)`. -/
def Sums.val (s : Sums) : ℝ :=
  2 * hh * (M * τ * ((s.gp : ℝ) - s.gm) - α * ((s.ip : ℝ) - s.im) - β * ((s.jp : ℝ) - s.jm)
    - unit * ((s.kp : ℝ) - s.km)) - α * ((s.qp : ℝ) - s.qm) + s.r

/-- The height of the plane above a corner. -/
def ht (i j k : ℕ) : ℝ := M * τ - i * α - j * β - k * unit

/-- The part of the sums for one strip. -/
def part (i j gp gm qp qm kp km : ℕ) : ℝ :=
  2 * hh * ((M * τ - i * α - j * β) * ((gp : ℝ) - gm) - unit * ((kp : ℝ) - km)) - α * ((qp : ℝ) - qm)
end

variable {M : ℕ} {α β τ : ℝ}

theorem done (i j gp gm qp qm kp km : ℕ) (s : Sums) :
    Sums.val M α β τ ⟨s.gp + gp, s.gm + gm, s.ip + i * gp, s.im + i * gm, s.jp + j * gp, s.jm + j * gm, s.qp + qp,
      s.qm + qm, s.kp + kp, s.km + km, s.r⟩ = Sums.val M α β τ s + part M α β τ i j gp gm qp qm kp km := by
  unfold Sums.val part; push_cast; ring

theorem walls_ok {L : Lists} {base i j a lo hi x r : ℕ} (h0 : 0 < α) (h1 : (lo : ℝ) ≤ α) (h2 : α ≤ hi)
    {y0 : ℕ} (q1 : (x : ℝ) - y0 - r ≤ ht M α β τ i j 0) (q2 : ht M α β τ i j 0 ≤ x - y0 + r)
    (n : ℕ) : ∀ (k gp gm qp qm kp km : ℕ) (s : Sums),
    (∀ k', k ≤ k' → k' < k + n → L.p.getD (base + k') 0 = 0 ∨ L.m.getD (base + k') 0 = 0) →
    Sums.val M α β τ s + part M α β τ i j gp gm qp qm kp km + (hh : ℝ) ^ 2 * ∑ k' ∈ range n,
      ((L.p.getD (base + (k + k')) 0 : ℝ) - L.m.getD (base + (k + k')) 0) * psi (ht M α β τ i j (k + k')) α ≤
    Sums.val M α β τ (walls L base i j a lo hi x r n k (y0 + k * unit) gp gm qp qm kp km s) := by
  have U0 : (0 : ℝ) < unit := by unfold unit; norm_num
  have hk : ∀ k : ℕ, ht M α β τ i j k = ht M α β τ i j 0 - k * unit := by
    intro k; unfold ht; push_cast; ring
  have hh0 : (0 : ℝ) < hh := by unfold hh; norm_num
  induction n with
  | zero =>
    intro k gp gm qp qm kp km s _
    unfold walls
    rw [done]; simp
  | succ n ih =>
    intro k gp gm qp qm kp km s hpm
    have q1' : (x : ℝ) - (y0 + k * unit : ℕ) - r ≤ ht M α β τ i j k := by rw [hk]; push_cast; linarith
    have q2' : ht M α β τ i j k ≤ x - (y0 + k * unit : ℕ) + r := by rw [hk]; push_cast; linarith
    unfold walls
    by_cases c : x + r ≤ y0 + k * unit
    · rw [ite_eq_left c, done]
      have c' : (x : ℝ) + r ≤ (y0 + k * unit : ℕ) := by exact_mod_cast c
      rw [sum_eq_zero, mul_zero, add_zero]
      intro k' _
      rw [psi_neg h0, mul_zero]
      rw [hk] at q2' ⊢
      have : (0 : ℝ) ≤ k' * unit := by positivity
      push_cast at c' q2' ⊢
      linarith
    · rw [ite_eq_right c]
      have e : y0 + k * unit + unit = y0 + (k + 1) * unit := by ring
      have hsum : ∑ k' ∈ range (n + 1), ((L.p.getD (base + (k + k')) 0 : ℝ) - L.m.getD (base + (k + k')) 0) *
          psi (ht M α β τ i j (k + k')) α = ∑ k' ∈ range n, ((L.p.getD (base + (k + 1 + k')) 0 : ℝ) -
          L.m.getD (base + (k + 1 + k')) 0) * psi (ht M α β τ i j (k + 1 + k')) α +
          ((L.p.getD (base + k) 0 : ℝ) - L.m.getD (base + k) 0) * psi (ht M α β τ i j k) α := by
        rw [sum_range_succ']
        simp only [add_zero]
        congr 1
        exact sum_congr rfl fun k' _ => by rw [show k + (k' + 1) = k + 1 + k' by ring]
      rw [hsum]
      have hpm' := fun k' (h : k + 1 ≤ k') (h' : k' < k + 1 + n) => hpm k' (by omega) (by omega)
      have hz := hpm k le_rfl (by omega)
      dsimp only
      rw [e]
      generalize L.p.getD (base + k) 0 = p at hz ⊢
      generalize L.m.getD (base + k) 0 = m at hz ⊢
      obtain ⟨sl, st⟩ := slope_ok a lo x (y0 + k * unit)
      generalize slope a lo x (y0 + k * unit) = l at sl st ⊢
      have sl' : (l : ℝ) ≤ hh := by exact_mod_cast sl
      have hq : ht M α β τ i j k = M * τ - i * α - j * β - k * unit := rfl
      split_ifs with c1 c2
      · have := ih (k + 1) gp gm qp qm kp km s hpm'
        subst c1 c2
        simpa using this
      · have := ih (k + 1) gp (gm + m * l) qp (qm + m * l * l) kp (km + m * l * k) s hpm'
        refine le_trans ?_ this
        subst c1
        have g := psi_ge (q := ht M α β τ i j k) (u := l / hh) h0 (by positivity) ((div_le_one hh0).2 sl')
        have g' := mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ (hh : ℝ) ^ 2 * m by positivity)
        have e' : (hh : ℝ) ^ 2 * m * (2 * (l / hh) * ht M α β τ i j k - (l / hh) ^ 2 * α) =
            m * (2 * l * hh * ht M α β τ i j k - l ^ 2 * α) := by field_simp
        rw [e', hq] at g'
        rw [hq]
        unfold part
        push_cast
        linarith
      · have := ih (k + 1) (gp + p * l) gm (qp + p * l * l) qm (kp + p * l * k) km
          { s with r := s.r + p * rest lo hi x (y0 + k * unit) r l } hpm'
        refine le_trans ?_ this
        have m0 : m = 0 := by omega
        subst m0
        have g := rest_ok h0 h1 h2 q1' q2' st
        have g' := mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ p by positivity)
        rw [hq] at g' ⊢
        unfold part Sums.val
        push_cast
        linarith

variable {T : Table}

theorem list_get (f : ℕ → ℕ → ℕ → ℕ) {i j k : ℕ} (hi : i < T.M) (hj : j < T.M + 1) (hk : k < T.M + 2) :
    (T.list f).getD ((i * (T.M + 1) + j) * (T.M + 2) + k) 0 = f i j k := by
  unfold Table.list
  have h1 : i * (T.M + 1) + j < T.M * (T.M + 1) := by
    calc i * (T.M + 1) + j < i * (T.M + 1) + (T.M + 1) := by omega
      _ = (i + 1) * (T.M + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  have h2 : (i * (T.M + 1) + j) * (T.M + 2) + k < T.M * (T.M + 1) * (T.M + 2) := by
    calc (i * (T.M + 1) + j) * (T.M + 2) + k < (i * (T.M + 1) + j) * (T.M + 2) + (T.M + 2) := by omega
      _ = (i * (T.M + 1) + j + 1) * (T.M + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  rw [memo_get _ h2]
  have e1 : ((i * (T.M + 1) + j) * (T.M + 2) + k) / (T.M + 2) = i * (T.M + 1) + j := block_div hk
  have e2 : ((i * (T.M + 1) + j) * (T.M + 2) + k) % (T.M + 2) = k := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have e3 : (i * (T.M + 1) + j) / (T.M + 1) = i := block_div hj
  have e4 : (i * (T.M + 1) + j) % (T.M + 1) = j := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [e1, e2, e3, e4]

/-- The second difference of the weights at the grid line `(j,k)` in the strip `i`. -/
def Table.dd (T : Table) (i j k : ℕ) : ℝ := (T.dp i j k : ℝ) - T.dm i j k

theorem strip_ok {a b t ra rb rt i j : ℕ} (hi : i < T.M) (hj : j < T.M + 1) (h0 : 0 < α)
    (ha : |α - a| ≤ ra) (hb : |β - b| ≤ rb) (hτ : |τ - t| ≤ rt) (s : Sums) :
    Sums.val T.M α β τ s + (hh : ℝ) ^ 2 * ∑ k ∈ range (T.M + 1), T.dd i j k * psi (ht T.M α β τ i j k) α ≤
      Sums.val T.M α β τ (strip T.M T.lists a b t ra rb rt i j s) := by
  rw [abs_le] at ha hb hτ
  have U0 : (0 : ℝ) < unit := by unfold unit; norm_num
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have M0 : (0 : ℝ) ≤ T.M := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_left ha.1 i0
  have a2 := mul_le_mul_of_nonneg_left ha.2 i0
  have b1 := mul_le_mul_of_nonneg_left hb.1 j0
  have b2 := mul_le_mul_of_nonneg_left hb.2 j0
  have t1 := mul_le_mul_of_nonneg_left hτ.1 M0
  have t2 := mul_le_mul_of_nonneg_left hτ.2 M0
  unfold strip
  dsimp only
  obtain ⟨x, hx⟩ : ∃ x, x = T.M * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = i * a + j * b := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = T.M * rt + i * ra + j * rb := ⟨_, rfl⟩
  rw [← hx, ← hy, ← hr]
  have hx' : (x : ℝ) = T.M * t := by exact_mod_cast hx
  have hy' : (y : ℝ) = i * a + j * b := by exact_mod_cast hy
  have hr' : (r : ℝ) = T.M * rt + i * ra + j * rb := by exact_mod_cast hr
  have q1 : (x : ℝ) - y - r ≤ ht T.M α β τ i j 0 := by unfold ht; push_cast; linarith
  have q2 : ht T.M α β τ i j 0 ≤ x - y + r := by unfold ht; push_cast; linarith
  have hk : ∀ k : ℕ, ht T.M α β τ i j k = ht T.M α β τ i j 0 - k * unit := by
    intro k; unfold ht; push_cast; ring
  by_cases c : x + r ≤ y
  · rw [ite_eq_left c]
    have c' : (x : ℝ) + r ≤ y := by exact_mod_cast c
    rw [sum_eq_zero, mul_zero, add_zero]
    intro k _
    have : (0 : ℝ) ≤ k * unit := by positivity
    rw [psi_neg h0 (by rw [hk]; linarith), mul_zero]
  · rw [ite_eq_right c]
    have h2 : α ≤ (a + ra : ℕ) := by push_cast; linarith
    have h1 : ((a - ra : ℕ) : ℝ) ≤ α := by
      rcases le_total a ra with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simpa using h0.le
      · rw [Nat.cast_sub h]; linarith
    obtain ⟨n, hn, hn'⟩ : ∃ n, n = (if y + r + (a + ra) ≤ x then min (T.M + 1) ((x - (y + r + (a + ra))) / unit + 1)
        else 0) ∧ n ≤ T.M + 1 := ⟨_, rfl, by split_ifs; exacts [min_le_left _ _, Nat.zero_le _]⟩
    rw [← hn]
    have low : ∀ k < n, α ≤ ht T.M α β τ i j k := by
      intro k hkn
      by_cases c2 : y + r + (a + ra) ≤ x
      · rw [ite_eq_left c2] at hn
        have k1 : k ≤ (x - (y + r + (a + ra))) / unit := by omega
        have k2 : k * unit ≤ x - (y + r + (a + ra)) := (Nat.le_div_iff_mul_le (by unfold unit; norm_num)).1 k1
        have k3 : k * unit + (y + r + (a + ra)) ≤ x := by omega
        have k4 : (k : ℝ) * unit + (y + r + (a + ra : ℕ)) ≤ x := by exact_mod_cast k3
        rw [hk]; linarith
      · rw [ite_eq_right c2] at hn; omega
    have p0 : T.lists.p0.getD ((i * (T.M + 1) + j) * (T.M + 2) + n) 0 = ∑ k ∈ range n, T.dp i j k := by
      rw [← sumTo_eq]; exact list_get _ hi hj (by omega)
    have m0 : T.lists.m0.getD ((i * (T.M + 1) + j) * (T.M + 2) + n) 0 = ∑ k ∈ range n, T.dm i j k := by
      rw [← sumTo_eq]; exact list_get _ hi hj (by omega)
    have p1 : T.lists.p1.getD ((i * (T.M + 1) + j) * (T.M + 2) + n) 0 = ∑ k ∈ range n, k * T.dp i j k := by
      rw [← sumTo_eq]; exact list_get _ hi hj (by omega)
    have m1 : T.lists.m1.getD ((i * (T.M + 1) + j) * (T.M + 2) + n) 0 = ∑ k ∈ range n, k * T.dm i j k := by
      rw [← sumTo_eq]; exact list_get _ hi hj (by omega)
    have gp : ∀ k < T.M + 1, T.lists.p.getD ((i * (T.M + 1) + j) * (T.M + 2) + k) 0 = T.dp i j k :=
      fun k hk => list_get _ hi hj (by omega)
    have gm : ∀ k < T.M + 1, T.lists.m.getD ((i * (T.M + 1) + j) * (T.M + 2) + k) 0 = T.dm i j k :=
      fun k hk => list_get _ hi hj (by omega)
    rw [p0, m0, p1, m1]
    refine le_trans ?_ (walls_ok (M := T.M) (β := β) (τ := τ) (y0 := y) h0 h1 h2 q1 q2 (T.M + 1 - n) n _ _ _ _ _ _ s ?_)
    · rw [add_assoc]
      refine add_le_add_right (le_of_eq ?_) _
      have split : ∑ k ∈ range (T.M + 1), T.dd i j k * psi (ht T.M α β τ i j k) α =
          ∑ k ∈ range n, T.dd i j k * psi (ht T.M α β τ i j k) α +
          ∑ k ∈ range (T.M + 1 - n), T.dd i j (n + k) * psi (ht T.M α β τ i j (n + k)) α := by
        rw [← sum_range_add, Nat.add_sub_cancel' hn']
      rw [split, mul_add]
      congr 1
      · have : ∀ k ∈ range n, T.dd i j k * psi (ht T.M α β τ i j k) α =
            T.dd i j k * (2 * (T.M * τ - i * α - j * β) - α) - 2 * unit * (k * T.dd i j k) := by
          intro k hk'
          rw [psi_pos h0 (low k (mem_range.1 hk'))]; unfold ht; ring
        rw [sum_congr rfl this, sum_sub_distrib, ← sum_mul, ← mul_sum]
        unfold part Table.dd
        simp only [mul_sub, sum_sub_distrib]
        push_cast
        ring
      · congr 1
        refine sum_congr rfl fun k hk' => ?_
        have := mem_range.1 hk'
        rw [gp _ (by omega), gm _ (by omega)]; rfl
    · intro k _ hk2
      rw [gp k (by omega), gm k (by omega)]
      unfold Table.dp Table.dm; omega

theorem fold_ok (n : ℕ) (f : ℕ → Sums → Sums) (X : ℕ → ℝ)
    (h : ∀ i < n, ∀ s, Sums.val M α β τ s + X i ≤ Sums.val M α β τ (f i s)) (s : Sums) :
    Sums.val M α β τ s + ∑ i ∈ range n, X i ≤ Sums.val M α β τ (n.fold (fun i _ s => f i s) s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fold_succ, sum_range_succ]
    have := ih fun i hi => h i (by omega)
    have := h n (by omega) (n.fold (fun i _ s => f i s) s)
    linarith

/-- The sum over all corners for the plane `(α,β,τ)`. -/
noncomputable def Table.N (T : Table) (α β τ : ℝ) : ℝ :=
  ∑ i ∈ range T.M, ∑ j ∈ range (T.M + 1), ∑ k ∈ range (T.M + 1), T.dd i j k * psi (ht T.M α β τ i j k) α

theorem sums_ok {a b t ra rb rt : ℕ} (h0 : 0 < α)
    (ha : |α - a| ≤ ra) (hb : |β - b| ≤ rb) (hτ : |τ - t| ≤ rt) :
    (hh : ℝ) ^ 2 * T.N α β τ ≤ Sums.val T.M α β τ (sums T.M T.lists a b t ra rb rt) := by
  unfold sums Table.N
  have := fold_ok (M := T.M) (α := α) (β := β) (τ := τ) T.M (fun i s => (T.M + 1).fold (fun j _ s =>
    strip T.M T.lists a b t ra rb rt i j s) s) (fun i => (hh : ℝ) ^ 2 * ∑ j ∈ range (T.M + 1),
      ∑ k ∈ range (T.M + 1), T.dd i j k * psi (ht T.M α β τ i j k) α) (by
    intro i hi s
    rw [mul_sum]
    exact fold_ok (T.M + 1) (fun j s => strip T.M T.lists a b t ra rb rt i j s) _
      (fun j hj s => strip_ok hi hj h0 ha hb hτ s) s) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rw [← mul_sum] at this
  refine le_trans (le_of_eq ?_) this
  unfold Sums.val; simp

/-- The claim for one plane, in units of `1/unit`. -/
def Claim (T : Table) (c d : ℕ) (α β τ : ℝ) : Prop := c * (unit + α + β) * T.N α β τ ≤ d * unit * β

theorem abs_mul_bound {x y r : ℝ} (h : |y| ≤ r) : x * y ≤ |x| * r :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))

theorem holds_ok {c d a b t ra rb rt : ℕ} (h : holds T.M T.lists c d a b t ra rb rt = true) (h0 : 0 < α)
    (hb0 : 0 < β) (ha : |α - a| ≤ ra) (hb : |β - b| ≤ rb) (ht' : |τ - t| ≤ rt) : Claim T c d α β τ := by
  unfold holds at h
  dsimp only at h
  rw [decide_eq_true_eq] at h
  have f := sums_ok (T := T) h0 ha hb ht'
  generalize sums T.M T.lists a b t ra rb rt = v at h f
  obtain ⟨v0, h_v0⟩ : ∃ x : ℤ, x = 2 * hh * (T.M * t * ((v.gp : ℤ) - v.gm) - a * ((v.ip : ℤ) - v.im) -
    b * ((v.jp : ℤ) - v.jm) - unit * ((v.kp : ℤ) - v.km)) - a * ((v.qp : ℤ) - v.qm) + v.r := ⟨_, rfl⟩
  obtain ⟨va, h_va⟩ : ∃ x : ℤ, x = -(2 * hh * ((v.ip : ℤ) - v.im) + ((v.qp : ℤ) - v.qm)) := ⟨_, rfl⟩
  obtain ⟨vb, h_vb⟩ : ∃ x : ℤ, x = -(2 * hh * ((v.jp : ℤ) - v.jm)) := ⟨_, rfl⟩
  obtain ⟨vt, h_vt⟩ : ∃ x : ℤ, x = 2 * hh * T.M * ((v.gp : ℤ) - v.gm) := ⟨_, rfl⟩
  rw [← h_v0, ← h_va, ← h_vb, ← h_vt] at h
  have f1 : (hh : ℝ) ^ 2 * T.N α β τ ≤ v0 + va * (α - a) + vb * (β - b) + vt * (τ - t) := by
    refine f.trans (le_of_eq ?_)
    rw [h_v0, h_va, h_vb, h_vt]; unfold Sums.val; push_cast; ring
  clear f h_v0 h_va h_vb h_vt
  have hh0 : (0 : ℝ) < (hh : ℝ) ^ 2 := by unfold hh; norm_num
  have U0 : (0 : ℝ) < unit := by unfold unit; norm_num
  have h' := (Int.cast_le (R := ℝ)).2 h
  simp only [Int.natCast_natAbs, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_abs, Int.cast_natCast,
    Int.cast_zero] at h'
  unfold Claim
  generalize T.N α β τ = N at f1 ⊢
  generalize (hh : ℝ) = H at *
  generalize (unit : ℝ) = U at *
  generalize hx : α - a = x at *
  generalize hy : β - b = y at *
  generalize hz : τ - t = z at *
  have eα : α = a + x := by linarith
  have eβ : β = b + y := by linarith
  have hs : 0 ≤ (c : ℝ) * (U + α + β) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have f' := mul_le_mul_of_nonneg_left f1 hs
  have p1 := abs_mul_bound (x := (c : ℝ) * ((U + a + b : ℝ) * vt)) ht'
  have p2 := abs_mul_bound (x := (c : ℝ) * ((U + a + b : ℝ) * va + v0)) ha
  have p3 := abs_mul_bound (x := (c : ℝ) * ((U + a + b : ℝ) * vb + v0) - d * U * (H * H)) hb
  have p4 : (c : ℝ) * ((x + y) * (vt * z + va * x + vb * y)) ≤
      c * ((ra + rb) * (|(vt : ℝ)| * rt + |(va : ℝ)| * ra + |(vb : ℝ)| * rb)) := by
    have s1 : |x + y| ≤ (ra : ℝ) + rb := (abs_add_le _ _).trans (add_le_add ha hb)
    have s2 : |vt * z + va * x + vb * y| ≤
        |(vt : ℝ)| * rt + |(va : ℝ)| * ra + |(vb : ℝ)| * rb := by
      refine (abs_add_three _ _ _).trans ?_
      simp only [abs_mul]
      gcongr
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul s1 s2 (abs_nonneg _) ((abs_nonneg _).trans s1)
  rw [eα, eβ] at f' ⊢
  have : H ^ 2 * (c * (U + (a + x) + (b + y)) * N) ≤ H ^ 2 * (d * U * (b + y)) := by linarith
  exact le_of_mul_le_mul_left this hh0

/-- Two halves cover an interval. -/
theorem half {x : ℝ} {c r : ℕ} (h0 : 0 ≤ x) (h : |x - c| ≤ r) :
    |x - ((c - (r + 1) / 2 : ℕ) : ℝ)| ≤ (((r + 1) / 2 : ℕ) : ℝ) ∨
    |x - ((c + (r + 1) / 2 : ℕ) : ℝ)| ≤ (((r + 1) / 2 : ℕ) : ℝ) := by
  have h2 : (r : ℝ) ≤ 2 * (((r + 1) / 2 : ℕ) : ℝ) := by
    have : r ≤ 2 * ((r + 1) / 2) := by omega
    exact_mod_cast this
  generalize (r + 1) / 2 = s at *
  rw [abs_le] at h
  rcases le_total x c with hc | hc
  · left
    rcases le_total c s with g | g
    · have : (c : ℝ) ≤ s := by exact_mod_cast g
      rw [Nat.sub_eq_zero_of_le g, abs_le]; push_cast; constructor <;> linarith
    · rw [Nat.cast_sub g, abs_le]; constructor <;> linarith
  · right; push_cast; rw [abs_le]; constructor <;> linarith

theorem both_eq (p : ℕ) (x y : Unit → Bool) : both p x y = (x () && y ()) := by
  unfold both; split_ifs <;> rfl

theorem run_ok {c d : ℕ} (f : ℕ) : ∀ {p a b t ra rb rt : ℕ}, run T.M T.lists c d f p a b t ra rb rt = true →
    ∀ {α β τ : ℝ}, 0 < α → α ≤ β → (unit : ℝ) ≤ T.M * (α + β) → 0 ≤ τ → τ ≤ unit + α + β →
    (2 * τ ≤ unit + α + β ∨ T.M * (α + β) = unit) →
    |α - a| ≤ ra → |β - b| ≤ rb → |τ - t| ≤ rt → Claim T c d α β τ := by
  induction f with
  | zero => intro p a b t ra rb rt h; simp [run] at h
  | succ f ih =>
    intro p a b t ra rb rt h α β τ h0 hab hs hτ0 hτ hm ha hb ht
    unfold run at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    have hb0 := h0.trans_le hab
    have M0 : (0 : ℝ) ≤ T.M := Nat.cast_nonneg _
    rcases h with (h | h) | h
    · exfalso
      unfold outside at h
      rw [decide_eq_true_eq] at h
      rw [abs_le] at ha hb ht
      rcases h with h | h | h | ⟨h, h'⟩
      · have : (b : ℝ) + rb + ra < a := by exact_mod_cast h
        linarith
      · have : (T.M : ℝ) * (a + ra + b + rb) < unit := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_left (show α + β ≤ a + ra + b + rb by linarith) M0
        linarith
      · have : (unit : ℝ) + a + ra + b + rb + rt < t := by exact_mod_cast h
        linarith
      · have g : (unit : ℝ) + a + ra + b + rb + 2 * rt < 2 * t := by exact_mod_cast h
        have g' : (unit : ℝ) + T.M * (ra + rb) < T.M * (a + b) := by exact_mod_cast h'
        have := mul_le_mul_of_nonneg_left (show (a : ℝ) + b - (ra + rb) ≤ α + β by linarith) M0
        rcases hm with hm | hm <;> linarith
    · exact holds_ok h h0 hb0 ha hb ht
    · split_ifs at h with c1 c2 <;> dsimp only at h <;> rw [both_eq, Bool.and_eq_true] at h
      · rcases half hτ0 ht with g | g
        · exact ih h.1 h0 hab hs hτ0 hτ hm ha hb g
        · exact ih h.2 h0 hab hs hτ0 hτ hm ha hb g
      · rcases half h0.le ha with g | g
        · exact ih h.1 h0 hab hs hτ0 hτ hm g hb ht
        · exact ih h.2 h0 hab hs hτ0 hτ hm g hb ht
      · rcases half hb0.le hb with g | g
        · exact ih h.1 h0 hab hs hτ0 hτ hm ha g ht
        · exact ih h.2 h0 hab hs hτ0 hτ hm ha g ht

/-! ## Back to the usual units -/

/-- The weighted sum for the plane `(a,b)` with height `s`. -/
noncomputable def Nk (T : Table) (a b s : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range T.M, ∑ j ∈ range (T.M + 1), T.dd i j k * psi (s - i * a - j * b - k) a

noncomputable def NN (T : Table) (a b s : ℝ) : ℝ := ∑ k ∈ range (T.M + 1), Nk T a b s k

theorem N_eq (hM : 0 < T.M) (a b s : ℝ) : T.N (unit * a) (unit * b) (unit * (s / T.M)) = unit * NN T a b s := by
  have hM' : (T.M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have U0 : (0 : ℝ) < unit := by unfold unit; norm_num
  unfold Table.N NN Nk
  have : ∀ i j k : ℕ, T.dd i j k * psi (ht T.M (unit * a) (unit * b) (unit * (s / T.M)) i j k) (unit * a) =
      unit * (T.dd i j k * psi (s - i * a - j * b - k) a) := by
    intro i j k
    rw [show ht T.M (unit * a) (unit * b) (unit * (s / T.M)) i j k = unit * (s - i * a - j * b - k) by
      unfold ht; field_simp, psi_scale _ _ U0]
    ring
  simp only [this, ← mul_sum]
  refine congrArg (fun x : ℝ => unit * x) ?_
  rw [sum_comm (s := range (T.M + 1)) (t := range T.M)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

theorem box_real {num : ℕ} (hrun : T.search num = true) (hM : 0 < T.M) {a b s : ℝ} (h0 : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) (h8 : 1 ≤ T.M * (a + b)) (hs0 : 0 ≤ s) (hs : s ≤ T.M * (1 + a + b))
    (hm : 2 * s ≤ T.M * (1 + a + b) ∨ T.M * (a + b) = 1) :
    T.M * num * (1 + a + b) * NN T a b s ≤ 20000 * T.total * b := by
  have hM' : (0 : ℝ) < T.M := by exact_mod_cast hM
  have U0 : (0 : ℝ) < unit := by unfold unit; norm_num
  have eU : ((unit / 2 : ℕ) : ℝ) = unit / 2 := by unfold unit; norm_num
  have eU3 : ((3 * (unit / 2) : ℕ) : ℝ) = 3 * (unit / 2) := by unfold unit; norm_num
  have t1 : s / T.M ≤ 1 + a + b := by rw [div_le_iff₀ hM']; linarith
  have t0 : 0 ≤ s / T.M := div_nonneg hs0 hM'.le
  have m1 := mul_le_mul_of_nonneg_left t1 U0.le
  have m0 := mul_nonneg U0.le t0
  have a1 := mul_pos U0 h0
  have ab := mul_le_mul_of_nonneg_left hab U0.le
  have b1 := mul_le_mul_of_nonneg_left hb U0.le
  have := run_ok 80 hrun (α := unit * a) (β := unit * b) (τ := unit * (s / T.M)) a1 ab
    (by have := mul_le_mul_of_nonneg_left h8 U0.le; linarith) m0 (by linarith)
    (by
      rcases hm with h | h
      · left
        have : 2 * (s / T.M) ≤ 1 + a + b := by rw [← mul_div_assoc, div_le_iff₀ hM']; linarith
        have := mul_le_mul_of_nonneg_left this U0.le
        linarith
      · right; rw [← mul_add]; linear_combination unit * h)
    (by rw [eU, abs_le]; constructor <;> linarith)
    (by rw [eU, abs_le]; constructor <;> linarith)
    (by rw [eU3, abs_le]; constructor <;> linarith)
  unfold Claim at this
  rw [N_eq hM] at this
  push_cast at this
  have U2 : (0 : ℝ) < (unit : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ U2
  linarith

end Cube
