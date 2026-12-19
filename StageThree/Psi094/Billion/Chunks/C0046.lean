import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0046

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (197132288, 199229440]. -/
theorem ok :
    checkSieveChunk1e8 (trim 199229440 ps) 752 8
      216748947817427092596 216749355131754790368 20999996106824 20999999771546 p0046
      219050292702381345924 219050702175611857173 21011631256968 21011634925786 = true := by decide +kernel

end Psi094.Billion.Chunks.C0046
