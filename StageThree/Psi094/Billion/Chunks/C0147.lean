import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0147

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (408944640, 411041792]. -/
theorem ok :
    checkFast (trim 411041792 ps) 1560 8
      449640291396153234759 449640863935405453273 21802314786509 21802318864927 p0147
      451945790827599602700 451946364394617854835 21807938897339 21807942979853 = true := by decide +kernel

end Psi094.Billion.Chunks.C0147
