import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0148

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (411041792, 413138944]. -/
theorem ok :
    checkFast (trim 413138944 ps) 1568 8
      451945790827599602700 451946364394617854835 21807938897339 21807942979853 p0148
      454251698276894434466 454252272856140025970 21813534386470 21813538473080 = true := by decide +kernel

end Psi094.Billion.Chunks.C0148
