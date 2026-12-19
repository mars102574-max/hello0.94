import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0338

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (809500672, 811597824]. -/
theorem ok :
    checkFast (trim 811597824 ps) 3088 8
      890063398938182602754 890064156734229100036 22553102510767 22553107371521 p0338
      892367140502842917563 892367899242120556300 22555947301059 22555952165909 = true := by decide +kernel

end Psi094.Billion.Chunks.C0338
