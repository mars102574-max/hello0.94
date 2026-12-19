import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0451

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1046478848, 1048576000]. -/
theorem ok :
    checkFast (trim 1048576000 ps) 3992 8
      1150624816119307658965 1150625719745493294967 22835422472394 22835427795996 p0451
      1152925629291056963039 1152926535413189478481 22837623695157 22837629022855 = true := by decide +kernel

end Psi094.Billion.Chunks.C0451
