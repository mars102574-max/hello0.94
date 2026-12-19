import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0266

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (658505728, 660602880]. -/
theorem ok :
    checkFast (trim 660602880 ps) 2512 8
      724037629328949938799 724038314872196283669 22326114656294 22326119222136 p0266
      726345236069285608703 726345922551315626630 22329610719399 22329615289337 = true := by decide +kernel

end Psi094.Billion.Chunks.C0266
