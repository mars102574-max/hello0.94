import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0388

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (914358272, 916455424]. -/
theorem ok :
    checkFast (trim 916455424 ps) 3488 8
      1005344607472886602125 1005345423668541053867 22687028282200 22687033347754 p0388
      1007656131394550666984 1007656949241472270995 22689547208477 22689552278127 = true := by decide +kernel

end Psi094.Billion.Chunks.C0388
