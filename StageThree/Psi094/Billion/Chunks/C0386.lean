import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0386

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (910163968, 912261120]. -/
theorem ok :
    checkFast (trim 912261120 ps) 3472 8
      1000730478332802461579 1000731292025095455323 22681973050959 22681978108321 p0386
      1003039416303242080660 1003040231454492845970 22684503571898 22684508633356 = true := by decide +kernel

end Psi094.Billion.Chunks.C0386
