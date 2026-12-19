import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0448

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1040187392, 1042284544]. -/
theorem ok :
    checkFast (trim 1042284544 ps) 3968 8
      1143707190624295178828 1143708089535244156622 22828792238749 22828797550063 p0448
      1146013900546273494392 1146014800697138181262 22831006761997 22831012077407 = true := by decide +kernel

end Psi094.Billion.Chunks.C0448
