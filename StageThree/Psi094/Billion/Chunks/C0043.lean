import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0043

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (190840832, 192937984]. -/
theorem ok :
    checkSieveChunk1e8 (trim 192937984 ps) 728 8
      209835425200289774786 209835825965921020955 20964333150115 20964336802549 p0043
      212137138304295673627 212137541262713371065 20976349788138 20976353444668 = true := by decide +kernel

end Psi094.Billion.Chunks.C0043
