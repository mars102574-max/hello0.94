import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0389

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (916455424, 918552576]. -/
theorem ok :
    checkFast (trim 918552576 ps) 3496 8
      1007656131394550666984 1007656949241472270995 22689547208477 22689552278127 p0389
      1009957500673780336149 1009958319570120582351 22692060377206 22692065450952 = true := by decide +kernel

end Psi094.Billion.Chunks.C0389
