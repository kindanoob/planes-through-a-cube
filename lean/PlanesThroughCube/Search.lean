import CubeCheck

/-!
# The two finite checks

Lean runs `Table.check` as compiled code. The second check needs several minutes.
-/
namespace Cube

/-- The table with 8 blocks on each side, about 43,000 boxes. -/
theorem check8 : table8.check 8 313375792 5825 120290000 150000000 = true := by native_decide

/-- The table with 32 blocks on each side, about 5.9 million boxes. -/
theorem check32 : table32.check 32 20813351392 6055 1892900000 3385000000 = true := by native_decide

end Cube
