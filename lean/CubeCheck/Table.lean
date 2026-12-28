/-!
# Tables of weights

Plain functions on whole numbers.
-/
namespace Cube

/-- Weights for a cube of `M × M × M` blocks. `tab` lists them for `i ≤ j ≤ k < M/2`. -/
structure Table where
  M : Nat
  tab : Array Nat

/-- The distance of block `i` from the nearer end. -/
def fold (M i : Nat) : Nat := min i (M - 1 - i)

/-- The place of the blocks `x, y, z` in the list, in any order. -/
def place (x y z : Nat) : Nat :=
  let c := max x (max y z)
  let a := min x (min y z)
  let b := x + y + z - c - a
  c * (c + 1) * (c + 2) / 6 + b * (b + 1) / 2 + a

/-- The weight of the block `(i,j,k)`, and `0` outside the cube. -/
def Table.w (T : Table) (i j k : Nat) : Nat :=
  if i < T.M ∧ j < T.M ∧ k < T.M then T.tab.getD (place (fold T.M i) (fold T.M j) (fold T.M k)) 0 else 0

/-- The sum of `f` over `0, …, n-1`. -/
def sumTo (n : Nat) (f : Nat → Nat) : Nat := n.fold (fun i _ s => s + f i) 0
/-- The largest `f i` with `i < n`, and `0` for `n = 0`. -/
def maxTo (n : Nat) (f : Nat → Nat) : Nat := n.fold (fun i _ s => max s (f i)) 0

/-- A list of the values `f 0, …, f (n-1)`. -/
def memo (n : Nat) (f : Nat → Nat) : Array Nat := Array.ofFn (n := n) fun i => f i

/-- The weight below the wall `k`. -/
def Table.below (T : Table) (p q k : Nat) : Nat := if k = 0 then 0 else T.w p q (k - 1)

/-- The sum of all weights. -/
def Table.total (T : Table) : Nat := sumTo T.M fun i => sumTo T.M fun j => sumTo T.M fun k => T.w i j k

end Cube
