import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0161

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (438304768, 440401920]. -/
theorem ok :
    checkFast (trim 440401920 ps) 1672 8
      481917966401222792189 481918553039908487805 21878549058730 21878553194492 p0161
      484223410164489889408 484223997789179938980 21883797332592 21883801472450 = true := by decide +kernel

end Psi094.Billion.Chunks.C0161
