import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0156

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (427819008, 429916160]. -/
theorem ok :
    checkFast (trim 429916160 ps) 1632 8
      470393609063834419570 470394190736568431252 21851925211622 21851929326904 p0156
      472698778844100594901 472699361511617155123 21857301805337 21857305924715 = true := by decide +kernel

end Psi094.Billion.Chunks.C0156
