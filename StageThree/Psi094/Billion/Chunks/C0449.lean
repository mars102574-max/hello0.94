import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0449

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1042284544, 1044381696]. -/
theorem ok :
    checkFast (trim 1044381696 ps) 3976 8
      1146013900546273494392 1146014800697138181262 22831006761997 22831012077407 p0449
      1148320513981347216387 1148321415867090476719 22833216833928 22833222153434 = true := by decide +kernel

end Psi094.Billion.Chunks.C0449
