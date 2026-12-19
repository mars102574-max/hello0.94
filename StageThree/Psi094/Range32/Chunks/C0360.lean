import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0360
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1828716544,1830813696]. -/
theorem ok :
    finalOK (runWide bank 872 ⟨2010699358115844190000,2010700559579967261066,23449150793656,23449157645067,p0360,true⟩)
      2013003576478012525685 2013004778744046648088 23450410977183 23450417832690 = true := by decide +kernel

end Psi094.Range32.Chunks.C0360
