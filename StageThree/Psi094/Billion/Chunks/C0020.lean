import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0020

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (142606336, 144703488]. -/
theorem ok :
    checkSieveChunk1e8 (trim 144703488 ps) 544 8
      156795428215823712803 156795778637885665578 20643988503856 20643992062082 p0020
      159106499644101334820 159106852319176528976 20660040051514 20660043613836 = true := by decide +kernel

end Psi094.Billion.Chunks.C0020
