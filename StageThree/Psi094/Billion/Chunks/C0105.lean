import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0105

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (320864256, 322961408]. -/
theorem ok :
    checkFast (trim 322961408 ps) 1224 8
      352795024188993407727 352795551042626043874 21535615532057 21535619438443 p0105
      355097230861687892111 355097758880855427065 21542778497287 21542782407769 = true := by decide +kernel

end Psi094.Billion.Chunks.C0105
