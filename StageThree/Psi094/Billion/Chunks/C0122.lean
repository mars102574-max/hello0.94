import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0122

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (356515840, 358612992]. -/
theorem ok :
    checkFast (trim 358612992 ps) 1360 8
      391991866060898103458 391992412168823840654 21651460609083 21651464585101 p0122
      394295437224777001685 394295984426558506177 21657909373964 21657913354078 = true := by decide +kernel

end Psi094.Billion.Chunks.C0122
