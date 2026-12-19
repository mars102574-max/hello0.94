import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0315

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (761266176, 763363328]. -/
theorem ok :
    checkFast (trim 763363328 ps) 2904 8
      837010074146997593482 837010807743897914616 22485554566405 22485559332951 p0315
      839318955865153083147 839319690376302289171 22488579358017 22488584128659 = true := by decide +kernel

end Psi094.Billion.Chunks.C0315
