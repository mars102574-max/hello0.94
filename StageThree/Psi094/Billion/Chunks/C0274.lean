import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0274

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (675282944, 677380096]. -/
theorem ok :
    checkFast (trim 677380096 ps) 2576 8
      742483680522792179800 742484373679062866192 22353776766186 22353781364796 p0274
      744785233042670811003 744785927178930875754 22357186104783 22357190707489 = true := by decide +kernel

end Psi094.Billion.Chunks.C0274
