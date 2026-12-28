import PlanesThroughCube.Imports

/-!
# What is proved

These are all definitions that the theorem uses.
-/
namespace Cube

/-- The plane `a x + b y + c z = t` in space. At least one of `a, b, c` is not zero. -/
structure Plane where
  (a b c t : ℝ)
  ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0

/-- The plane goes through the inside of the unit cell with the lowest corner `(i,j,k)`. -/
def Plane.Cuts (p : Plane) (i j k : ℕ) : Prop :=
  ∃ x y z : ℝ, (i < x ∧ x < i + 1) ∧ (j < y ∧ y < j + 1) ∧ (k < z ∧ z < k + 1) ∧
    p.a * x + p.b * y + p.c * z = p.t

/-- Together the planes cut every one of the `n³` cells of the cube `[0,n]³`. -/
def CutAll (n : ℕ) (planes : Finset Plane) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n, ∃ p ∈ planes, p.Cuts i j k

/-- The smallest number of planes that together cut every cell. -/
noncomputable def P (n : ℕ) : ℕ := sInf {K | ∃ planes : Finset Plane, planes.card = K ∧ CutAll n planes}

end Cube
