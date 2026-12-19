import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0219

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (559939584, 562036736]. -/
theorem ok :
    checkFast (trim 562036736 ps) 2136 8
      615656294607210480026 615656936289946326188 22147835178873 22147839552203 p0219
      617962463759977873084 617963106370169816965 22151945505281 22151949882707 = true := by decide +kernel

end Psi094.Billion.Chunks.C0219
