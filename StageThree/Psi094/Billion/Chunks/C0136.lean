import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0136

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (385875968, 387973120]. -/
theorem ok :
    checkFast (trim 387973120 ps) 1472 8
      424279417683600667146 424279978820752529715 21738472984980 21738477018342 p0136
      426586600488829486072 426587162690763955743 21744432410031 21744436447489 = true := by decide +kernel

end Psi094.Billion.Chunks.C0136
