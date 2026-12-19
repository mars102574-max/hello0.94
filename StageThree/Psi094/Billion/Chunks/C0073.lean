import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0073

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (253755392, 255852544]. -/
theorem ok :
    checkFast (trim 255852544 ps) 968 8
      279007905522342476690 279008381031716221876 21277618079285 21277621854599 p0073
      281317837096112797145 281318315089419182859 21286667606753 21286671386163 = true := by decide +kernel

end Psi094.Billion.Chunks.C0073
