import CubeCheck.Data

/-!
# The search over boxes of planes

`run` cuts the box of all planes into smaller boxes until one inequality with whole numbers holds
for each of them. This is the method of `second/main.go`. `PlanesThroughCube/Sound.lean` proves
that `run ... = true` implies the inequality for all real planes of the box.
-/
namespace Cube

structure Term where
  (i j k d : Int)

/-- Second difference of the weights at the grid line `(j,k)` in the strip `i`. -/
def dd (i j k : Nat) : Int := jumpZ j i k - if j = 0 then 0 else jumpZ (j - 1) i k

def allTerms : List Term :=
  (List.range 8).flatMap fun (i : Nat) => (List.range 9).flatMap fun (j : Nat) => (List.range 9).map fun (k : Nat) =>
    ⟨(i : Int), (j : Int), (k : Int), dd i j k⟩

def terms : List Term := allTerms.filter fun t => t.d != 0

/-- A linear function of the three shifts. -/
structure Lin where
  (c a b t : Int)

/-- An upper bound for `2^20 psi(q,a)`. -/
def top (q a : Int) : Int :=
  if q ≤ 0 then 0 else if a ≤ q then (2 * q - a) * 1048576 else -((-(q * q * 1048576)) / a)

/-- How far `psi` can be above the linear function at one corner. -/
def rest (l q a : Int) : Int := top q a - (2048 * l * q - l * l * a)

/-- A slope near the best one, from `0` to `1024`. -/
def slope (q a : Int) : Int := if q ≤ 0 then 0 else if a ≤ q then 1024 else q * 1024 / a

/-- `a`, `b`, `t` are the centre and `ra`, `rb`, `rt` the half sides, in units of `2^-18`. -/
def add (a b t ra rb rt : Int) (v : Lin) (e : Term) : Lin :=
  let q := 8 * t - e.i * a - e.j * b - e.k * 262144
  let r := 8 * rt + e.i * ra + e.j * rb
  let l := slope q a
  let R := if e.d ≤ 0 then 0 else
    max (max (rest l (q - r) (a - ra)) (rest l (q - r) (a + ra)))
      (max (rest l (q + r) (a - ra)) (rest l (q + r) (a + ra)))
  ⟨v.c + e.d * (2048 * l * q - l * l * a + R), v.a - e.d * (2048 * l * e.i + l * l),
    v.b - e.d * (2048 * l * e.j), v.t + e.d * (16384 * l)⟩

/-- The inequality for a whole box. `313375792` is the sum of all weights, `100/233 = 1/(4·0.5825)`. -/
def holds (a b t ra rb rt : Int) : Bool :=
  let v := terms.foldl (add a b t ra rb rt) ⟨0, 0, 0, 0⟩
  let s := 262144 + a + b
  let L := 100 * 313375792 * 262144 * 1048576
  decide (ra ≤ a ∧ 233 * (s * v.c) - L * b + 233 * (s * v.t).natAbs * rt + 233 * (s * v.a + v.c).natAbs * ra
    + (233 * (s * v.b + v.c) - L).natAbs * rb
    + 233 * (ra + rb) * (v.t.natAbs * rt + v.a.natAbs * ra + v.b.natAbs * rb) ≤ 0)

/-- No plane with `a ≤ b`, `a + b ≥ 1/8`, `t ≤ 1 + a + b` is in the box. -/
def outside (a b t ra rb rt : Int) : Bool :=
  decide (b + rb < a - ra ∨ 8 * (a + ra + b + rb) < 262144 ∨ 262144 + a + ra + b + rb < t - rt)

def run : Nat → Int → Int → Int → Int → Int → Int → Bool
  | 0, _, _, _, _, _, _ => false
  | f + 1, a, b, t, ra, rb, rt =>
    outside a b t ra rb rt || holds a b t ra rb rt ||
      if ra ≤ rt ∧ rb ≤ rt then
        let s := (rt + 1) / 2; run f a b (t - s) ra rb s && run f a b (t + s) ra rb s
      else if rb ≤ ra then
        let s := (ra + 1) / 2; run f (a - s) b t s rb rt && run f (a + s) b t s rb rt
      else
        let s := (rb + 1) / 2; run f a (b - s) t ra s rt && run f a (b + s) t ra s rt

/-- All planes with `0 ≤ a, b ≤ 1` and `0 ≤ t ≤ 3`. (It is a function, so that the search does not start
whenever the compiled library is loaded.) -/
def runAll (_ : Unit) : Bool := run 60 131072 131072 393216 131072 131072 393216

end Cube
