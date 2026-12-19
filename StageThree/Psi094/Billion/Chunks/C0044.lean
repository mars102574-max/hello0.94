import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0044

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (192937984, 195035136]. -/
theorem ok :
    checkSieveChunk1e8 (trim 195035136 ps) 736 8
      212137138304295673627 212137541262713371065 20976349788138 20976353444668 p0044
      214448443587220483028 214448848753496423622 20988236514108 20988240174734 = true := by decide +kernel

end Psi094.Billion.Chunks.C0044
