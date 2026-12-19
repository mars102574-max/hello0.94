import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0003
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1080033280,1082130432]. -/
theorem ok :
    finalOK (runWide bank 515 ⟨1187511568528172728847,1187512495916024845442,22870123907280,22870129296418,p0003,true⟩)
      1189821490191534146247 1189822418334240516146 22872256809638 22872262202872 = true := by decide +kernel

end Psi094.Range32.Chunks.C0003
