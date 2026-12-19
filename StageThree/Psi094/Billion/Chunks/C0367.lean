import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0367

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (870318080, 872415232]. -/
theorem ok :
    checkFast (trim 872415232 ps) 3320 8
      956928307464408197684 956929098895943046702 22632752332197 22632757311735 p0367
      959232410940990316528 959233203370490055430 22635398568327 22635403551961 = true := by decide +kernel

end Psi094.Billion.Chunks.C0367
