import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0036

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (176160768, 178257920]. -/
theorem ok :
    checkSieveChunk1e8 (trim 178257920 ps) 672 8
      193694573145183616688 193694958782128523971 20876325276637 20876328900399 p0036
      196005426822583330292 196005814603970109490 20889337398403 20889341026261 = true := by decide +kernel

end Psi094.Billion.Chunks.C0036
