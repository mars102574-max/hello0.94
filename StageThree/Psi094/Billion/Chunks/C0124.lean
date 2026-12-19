import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0124

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (360710144, 362807296]. -/
theorem ok :
    checkFast (trim 362807296 ps) 1376 8
      396595630401644278615 396596178691796233527 21664320536931 21664324521141 p0124
      398902385270101026847 398902934648212493280 21670694533312 21670698521618 = true := by decide +kernel

end Psi094.Billion.Chunks.C0124
