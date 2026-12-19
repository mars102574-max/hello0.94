import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0446

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1035993088, 1038090240]. -/
theorem ok :
    checkFast (trim 1038090240 ps) 3952 8
      1139088672128243727547 1139089567596537628302 22824349766322 22824355069444 p0446
      1141397238842700676493 1141398136021704920576 22826573246217 22826578553435 = true := by decide +kernel

end Psi094.Billion.Chunks.C0446
