import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0050

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (205520896, 207618048]. -/
theorem ok :
    checkSieveChunk1e8 (trim 207618048 ps) 784 8
      225971003076677928221 225971418884407401856 21045815712882 21045819393988 p0050
      228278015855704625337 228278433887048369232 21056978361303 21056982046505 = true := by decide +kernel

end Psi094.Billion.Chunks.C0050
