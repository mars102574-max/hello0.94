import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0037

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (178257920, 180355072]. -/
theorem ok :
    checkSieveChunk1e8 (trim 180355072 ps) 680 8
      196005426822583330292 196005814603970109490 20889337398403 20889341026261 p0037
      198311439939048612685 198311829821004860446 20902197328034 20902200959988 = true := by decide +kernel

end Psi094.Billion.Chunks.C0037
