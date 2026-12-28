import CubeCheck.Table

/-!
# The search over boxes of planes

`run` cuts the box of all planes into smaller boxes until one inequality with whole numbers holds
for each of them. The numbers `a, b, t` of a plane are in units of `1/unit`. All sums are natural numbers,
positive and negative terms are added separately, because that is much faster.
-/
namespace Cube

@[inline] def unit : Nat := 4194304
/-- Slopes are multiples of `1/hh`. -/
@[inline] def hh : Nat := 4096

/-- The second difference of the weights at the grid line `(j,k)` in the strip `i`: the positive terms. -/
def Table.plus (T : Table) (i j k : Nat) : Nat := T.w j i k + if j = 0 then 0 else T.below (j - 1) i k
/-- The negative terms. -/
def Table.minus (T : Table) (i j k : Nat) : Nat := T.below j i k + if j = 0 then 0 else T.w (j - 1) i k
def Table.dp (T : Table) (i j k : Nat) : Nat := T.plus i j k - T.minus i j k
def Table.dm (T : Table) (i j k : Nat) : Nat := T.minus i j k - T.plus i j k

/-- The numbers `dp`, `dm` and their sums from below, as lists. -/
structure Lists where
  (p m p0 m0 p1 m1 : Array Nat)

def Table.list (T : Table) (f : Nat → Nat → Nat → Nat) : Array Nat :=
  memo (T.M * (T.M + 1) * (T.M + 2)) fun x =>
    f (x / (T.M + 2) / (T.M + 1)) (x / (T.M + 2) % (T.M + 1)) (x % (T.M + 2))

def Table.lists (T : Table) : Lists where
  p := T.list T.dp
  m := T.list T.dm
  p0 := T.list fun i j k => sumTo k fun x => T.dp i j x
  m0 := T.list fun i j k => sumTo k fun x => T.dm i j x
  p1 := T.list fun i j k => sumTo k fun x => x * T.dp i j x
  m1 := T.list fun i j k => sumTo k fun x => x * T.dm i j x

/-- Sums over all terms so far. `g`: slope, `i`, `j`, `k`: slope times index, `q`: slope squared. -/
structure Sums where
  (gp gm ip im jp jm qp qm kp km r : Nat)

/-- Division, rounded up. -/
@[inline] def cdiv (x y : Nat) : Nat := (x + y - 1) / y

/-- A slope near the best one for the centre. The height is `x - y`. -/
@[inline] def slope (a lo x y : Nat) : Nat :=
  if x ≤ y then 0 else
    let q := x - y
    if a ≤ q then hh else if lo = 0 then (if a ≤ 2 * q then hh else 0) else q * hh / a

/-- How far `psi` can be above the linear function with slope `l` in the box. The height is between
`x - y - r` and `x - y + r`, and `a` is between `lo` and `hi`. -/
@[inline] def rest (lo hi x y r l : Nat) : Nat :=
  if l = 0 then
    if x + r ≤ y then 0 else
      let q := x + r - y
      if lo ≤ q then (2 * q - lo) * (hh * hh) else cdiv (q * q * (hh * hh)) lo
  else if l = hh then
    if y + r + hi ≤ x then 0 else if x ≤ y + r then (hi + 2 * (y + r - x)) * (hh * hh) else
      let z := y + r + hi - x
      cdiv (z * z * (hh * hh)) hi
  else
    let z := max ((x + r - y) * hh - l * lo) (l * hi + (y + r) * hh - x * hh)
    cdiv (z * z) lo

/-- The walls `k, …, k+n-1` of one strip. -/
def walls (L : Lists) (base i j a lo hi x r : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Sums → Sums
  | 0, _, _, gp, gm, qp, qm, kp, km, s =>
    ⟨s.gp + gp, s.gm + gm, s.ip + i * gp, s.im + i * gm, s.jp + j * gp, s.jm + j * gm, s.qp + qp, s.qm + qm,
      s.kp + kp, s.km + km, s.r⟩
  | n + 1, k, y, gp, gm, qp, qm, kp, km, s =>
    if x + r ≤ y then
      ⟨s.gp + gp, s.gm + gm, s.ip + i * gp, s.im + i * gm, s.jp + j * gp, s.jm + j * gm, s.qp + qp, s.qm + qm,
        s.kp + kp, s.km + km, s.r⟩
    else
      let p := L.p.getD (base + k) 0
      let m := L.m.getD (base + k) 0
      if p = 0 then
        if m = 0 then walls L base i j a lo hi x r n (k + 1) (y + unit) gp gm qp qm kp km s
        else
          let l := slope a lo x y
          let g := m * l
          walls L base i j a lo hi x r n (k + 1) (y + unit) gp (gm + g) qp (qm + g * l) kp (km + g * k) s
      else
        let l := slope a lo x y
        let g := p * l
        walls L base i j a lo hi x r n (k + 1) (y + unit) (gp + g) gm (qp + g * l) qm (kp + g * k) km
          { s with r := s.r + p * rest lo hi x y r l }

/-- One strip. The walls that are below every plane of the box are taken together. -/
def strip (M : Nat) (L : Lists) (a b t ra rb rt i j : Nat) (s : Sums) : Sums :=
  let x := M * t
  let y := i * a + j * b
  let r := M * rt + i * ra + j * rb
  if x + r ≤ y then s else
    let base := (i * (M + 1) + j) * (M + 2)
    let hi := a + ra
    let k := if y + r + hi ≤ x then min (M + 1) ((x - (y + r + hi)) / unit + 1) else 0
    let gp := hh * L.p0.getD (base + k) 0
    let gm := hh * L.m0.getD (base + k) 0
    walls L base i j a (a - ra) hi x r (M + 1 - k) k (y + k * unit) gp gm (hh * gp) (hh * gm)
      (hh * L.p1.getD (base + k) 0) (hh * L.m1.getD (base + k) 0) s

def sums (M : Nat) (L : Lists) (a b t ra rb rt : Nat) : Sums :=
  M.fold (fun i _ s => (M + 1).fold (fun j _ s => strip M L a b t ra rb rt i j s) s)
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The inequality for a whole box. `c = M num` and `d = 20000 total` with `num/10000` the claim. -/
def holds (M : Nat) (L : Lists) (c d a b t ra rb rt : Nat) : Bool :=
  let v := sums M L a b t ra rb rt
  let g : Int := v.gp - v.gm
  let gi : Int := v.ip - v.im
  let gj : Int := v.jp - v.jm
  let gk : Int := v.kp - v.km
  let gq : Int := v.qp - v.qm
  let v0 : Int := 2 * hh * (M * t * g - a * gi - b * gj - unit * gk) - a * gq + v.r
  let va : Int := -(2 * hh * gi + gq)
  let vb : Int := -(2 * hh * gj)
  let vt : Int := 2 * hh * M * g
  let s : Int := unit + a + b
  let e : Int := d * unit * (hh * hh)
  decide (c * (s * v0) - e * b + (c * (s * vt)).natAbs * rt + (c * (s * va + v0)).natAbs * ra
    + (c * (s * vb + v0) - e).natAbs * rb
    + c * (ra + rb) * (vt.natAbs * rt + va.natAbs * ra + vb.natAbs * rb) ≤ 0)

/-- No plane that we need is in the box. We need `a ≤ b`, `a + b ≥ 1/M`, `t ≤ 1 + a + b`, and
`t ≤ (1+a+b)/2` or `a + b = 1/M`. -/
def outside (M a b t ra rb rt : Nat) : Bool :=
  decide (b + rb + ra < a ∨ M * (a + ra + b + rb) < unit ∨ unit + a + ra + b + rb + rt < t ∨
    (unit + a + ra + b + rb + 2 * rt < 2 * t ∧ unit + M * (ra + rb) < M * (a + b)))

@[noinline] def join (x y : Task Bool) : Bool := x.get && y.get

/-- Both must be true. For `p > 0` they run at the same time. -/
@[inline] def both (p : Nat) (x y : Unit → Bool) : Bool :=
  if p = 0 then x () && y () else join (Task.spawn x) (Task.spawn y)

def run (M : Nat) (L : Lists) (c d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, p, a, b, t, ra, rb, rt =>
    outside M a b t ra rb rt || holds M L c d a b t ra rb rt ||
      if ra ≤ rt ∧ rb ≤ rt then
        let s := (rt + 1) / 2
        both p (fun _ => run M L c d f (p - 1) a b (t - s) ra rb s) (fun _ => run M L c d f (p - 1) a b (t + s) ra rb s)
      else if rb ≤ ra then
        let s := (ra + 1) / 2
        both p (fun _ => run M L c d f (p - 1) (a - s) b t s rb rt) (fun _ => run M L c d f (p - 1) (a + s) b t s rb rt)
      else
        let s := (rb + 1) / 2
        both p (fun _ => run M L c d f (p - 1) a (b - s) t ra s rt) (fun _ => run M L c d f (p - 1) a (b + s) t ra s rt)

/-- All planes with `0 ≤ a, b ≤ 1` and `0 ≤ t ≤ 3`, for the claim `num/10000`. -/
def Table.search (T : Table) (num : Nat) : Bool :=
  let L := T.lists
  run T.M L (T.M * num) (20000 * T.total) 80 12 (unit / 2) (unit / 2) (3 * (unit / 2))
    (unit / 2) (unit / 2) (3 * (unit / 2))

end Cube
