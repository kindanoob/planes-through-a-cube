import CubeCheck.Table

/-!
# The error terms

The ends of the half-planes for the walls `0, …, M` form a ladder.
`farey` bounds what ladders with a fixed step can collect, for all steps, one gap of the Farey sequence of
order `M` after the other. `slowMax` and `fastMax` only use that a step is at most, or at least, one column.
-/
namespace Cube

/-- `|jump|` in column `c` of the row `r` at the wall `k`. -/
def Table.aj (T : Table) (r k c : Nat) : Nat :=
  let x := T.w c r k; let y := T.below c r k; (x - y) + (y - x)

/-- What a ladder collects in one row. The step `k` lies in column `(x - k v) / u`. -/
def collect (M : Nat) (A : Array Nat) (r u v x : Nat) : Nat :=
  sumTo (M + 1) fun k =>
    if k * v ≤ x then
      let c := (x - k * v) / u
      if c < M then A.getD ((r * (M + 1) + k) * M + c) 0 else 0
    else 0

/-- The most in one row. -/
def rowMax (M : Nat) (A : Array Nat) (u v r : Nat) : Nat :=
  maxTo (M + 1) fun i => maxTo (M + 1) fun k => collect M A r u v (i * u + k * v)

/-- All rows together. -/
def rows (M : Nat) (A : Array Nat) (u v : Nat) : Nat := sumTo M fun r => rowMax M A u v r

/-- Goes through the gaps `a/b, a'/b'` up to `1`. `s` is the largest sum for slow ladders so far. -/
def farey (M : Nat) (A : Array Nat) (E : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, a, b, a', b', s =>
    let u := b + b'
    let v := a + a'
    let slow := rows M A u v
    let fast := rows M A v u
    let s := max s slow
    decide (a' * b = a * b' + 1 ∧ M < b + b' ∧ 0 < b ∧ 0 < b' ∧ fast + slow + s ≤ E) &&
      (decide (b' ≤ a') || (let q := (M + b) / b'; farey M A E f a' b' (q * a' - a) (q * b' - b) s))

/-- The memory for `farey`. -/
def Table.ajs (T : Table) : Array Nat :=
  memo (T.M * (T.M + 1) * T.M) fun x => T.aj (x / T.M / (T.M + 1)) (x / T.M % (T.M + 1)) (x % T.M)

/-- `val k c` is the value of column `c` at the wall `k`. The states are `0` for the left outside,
`c + 1` for column `c` and `M + 1` for the right outside. -/
def state (M : Nat) (val : Nat → Nat → Nat) (k s : Nat) : Nat := if 1 ≤ s ∧ s ≤ M then val k (s - 1) else 0

/-- The most that a ladder can collect from the last `n` walls, for each state at the first of them. -/
def slowVec (M : Nat) (val : Nat → Nat → Nat) : Nat → Array Nat
  | 0 => memo (M + 2) fun _ => 0
  | n + 1 => let t := slowVec M val n
    memo (M + 2) fun s => state M val (M - n) s + max (t.getD s 0) (t.getD (s - 1) 0)

def fastVec (M : Nat) (val : Nat → Nat → Nat) : Nat → Array Nat
  | 0 => memo (M + 2) fun _ => 0
  | n + 1 => let t := fastVec M val n
    memo (M + 2) fun s => state M val (M - n) s +
      max (maxTo s fun u => t.getD u 0) (if s = 0 ∨ s = M + 1 then t.getD s 0 else 0)

def slowMax (M : Nat) (val : Nat → Nat → Nat) : Nat :=
  let t := slowVec M val (M + 1); maxTo (M + 2) fun s => t.getD s 0
def fastMax (M : Nat) (val : Nat → Nat → Nat) : Nat :=
  let t := fastVec M val (M + 1); maxTo (M + 2) fun s => t.getD s 0

/-- The weight in the row before `j`. -/
def Table.prev (T : Table) (c j k : Nat) : Nat := if j = 0 then 0 else T.w c (j - 1) k
def Table.prevBelow (T : Table) (c j k : Nat) : Nat := if j = 0 then 0 else T.below c (j - 1) k

/-- At a height between two rows of blocks: the larger one of the jump up in row `j`
and the jump down in row `j - 1`, and the other way round. -/
def Table.k1 (T : Table) (j k c : Nat) : Nat := max (T.w c j k - T.below c j k) (T.prevBelow c j k - T.prev c j k)
def Table.k2 (T : Table) (j k c : Nat) : Nat := max (T.below c j k - T.w c j k) (T.prev c j k - T.prevBelow c j k)

def Table.kSlow (T : Table) : Nat :=
  sumTo (T.M + 1) fun j => max (slowMax T.M (T.k1 j)) (slowMax T.M (T.k2 j))
def Table.kFast (T : Table) : Nat :=
  sumTo (T.M + 1) fun j => max (fastMax T.M (T.k1 j)) (fastMax T.M (T.k2 j))

/-- The largest difference of the jumps on both sides of a wall between two columns. -/
def Table.hh (T : Table) (i k : Nat) : Nat :=
  maxTo T.M fun j => (T.w i j k + (if i = 0 then 0 else T.below (i - 1) j k))
    - (T.below i j k + (if i = 0 then 0 else T.w (i - 1) j k))
def Table.hSum (T : Table) : Nat := sumTo (T.M + 1) fun i => sumTo (T.M + 1) fun k => T.hh i k

/-- `E` bounds the error at the heights inside the rows, `Z` the rest. -/
def Table.rounding (T : Table) (E Z : Nat) : Bool :=
  farey T.M T.ajs E (T.M * T.M) 0 1 1 T.M 0 && decide (4 * (T.kFast + 2 * T.kSlow) + 3 * T.hSum ≤ 4 * Z)

end Cube
