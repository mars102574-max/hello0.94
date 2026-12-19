import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0135

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (383778816, 385875968]. -/
theorem ok :
    checkFast (trim 385875968 ps) 1464 8
      421977221185837209049 421977781266459328565 21732481083134 21732485112400 p0135
      424279417683600667146 424279978820752529715 21738472984980 21738477018342 = true := by decide +kernel

end Psi094.Billion.Chunks.C0135
