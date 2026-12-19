import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0038

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (180355072, 182452224]. -/
theorem ok :
    checkSieveChunk1e8 (trim 182452224 ps) 688 8
      198311439939048612685 198311829821004860446 20902197328034 20902200959988 p0038
      200609478732274925132 200609870756285152558 20914908584685 20914912220735 = true := by decide +kernel

end Psi094.Billion.Chunks.C0038
