import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0387

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (912261120, 914358272]. -/
theorem ok :
    checkFast (trim 914358272 ps) 3480 8
      1003039416303242080660 1003040231454492845970 22684503571898 22684508633356 p0387
      1005344607472886602125 1005345423668541053867 22687028282200 22687033347754 = true := by decide +kernel

end Psi094.Billion.Chunks.C0387
