import CubeCheck.Box

namespace Cube
/-- The box search ends with no box left. Lean runs `runAll` as compiled code (about a minute). -/
theorem runAll_true : runAll () = true := by native_decide
end Cube
