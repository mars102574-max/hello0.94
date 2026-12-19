import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0058
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1195376640,1197473792]. -/
theorem ok :
    finalOK (runWide bank 570 ⟨1314325314681865654449,1314326283475062050846,22981690662079,22981696276497,p0058,true⟩)
      1316629325712496537974 1316630295257420447693 22983617937809 22983623556323 = true := by decide +kernel

end Psi094.Range32.Chunks.C0058
