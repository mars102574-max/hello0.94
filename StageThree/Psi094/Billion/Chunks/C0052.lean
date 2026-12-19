import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0052

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (209715200, 211812352]. -/
theorem ok :
    checkSieveChunk1e8 (trim 211812352 ps) 800 8
      230584884104781392361 230585304558990355398 21068028820392 21068032509690 p0052
      232889229578251651701 232889652391296384429 21078969322817 21078973016211 = true := by decide +kernel

end Psi094.Billion.Chunks.C0052
