import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0051

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (207618048, 209715200]. -/
theorem ok :
    checkSieveChunk1e8 (trim 209715200 ps) 792 8
      228278015855704625337 228278433887048369232 21056978361303 21056982046505 p0051
      230584884104781392361 230585304558990355398 21068028820392 21068032509690 = true := by decide +kernel

end Psi094.Billion.Chunks.C0051
