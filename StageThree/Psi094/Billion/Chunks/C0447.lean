import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0447

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1038090240, 1040187392]. -/
theorem ok :
    checkFast (trim 1040187392 ps) 3960 8
      1141397238842700676493 1141398136021704920576 22826573246217 22826578553435 p0447
      1143707190624295178828 1143708089535244156622 22828792238749 22828797550063 = true := by decide +kernel

end Psi094.Billion.Chunks.C0447
