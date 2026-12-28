import CubeCheck.Box
import CubeCheck.Rounding
import CubeCheck.Data

namespace Cube

/-- Everything that the proof needs to know about a table: its size and total weight, the bounds `E`, `Z`
for the error terms, and that the box search for the claim `num/10000` ends with no box left. -/
def Table.check (T : Table) (M total num E Z : Nat) : Bool :=
  decide (T.M = M ∧ T.total = total) && T.rounding E Z && T.search num

end Cube
