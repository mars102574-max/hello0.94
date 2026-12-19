import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0059
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1197473792,1199570944]. -/
theorem ok :
    finalOK (runWide bank 571 ⟨1316629325712496537974,1316630295257420447693,22983617937809,22983623556323,p0059,true⟩)
      1318939379189607728968 1318940349488249709521 22985541841224 22985547463834 = true := by decide +kernel

end Psi094.Range32.Chunks.C0059
