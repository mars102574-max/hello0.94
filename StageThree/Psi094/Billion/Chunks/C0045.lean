import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0045

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (195035136, 197132288]. -/
theorem ok :
    checkSieveChunk1e8 (trim 197132288 ps) 744 8
      214448443587220483028 214448848753496423622 20988236514108 20988240174734 p0045
      216748947817427092596 216749355131754790368 20999996106824 20999999771546 = true := by decide +kernel

end Psi094.Billion.Chunks.C0045
