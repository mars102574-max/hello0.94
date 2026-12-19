import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0072

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (251658240, 253755392]. -/
theorem ok :
    checkFast (trim 253755392 ps) 960 8
      276706107933063181213 276706580131286339203 21268493451224 21268497222442 p0072
      279007905522342476690 279008381031716221876 21277618079285 21277621854599 = true := by decide +kernel

end Psi094.Billion.Chunks.C0072
