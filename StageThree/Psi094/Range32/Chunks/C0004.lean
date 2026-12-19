import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0004
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1082130432,1084227584]. -/
theorem ok :
    finalOK (runWide bank 516 ⟨1189821490191534146247,1189822418334240516146,22872256809638,22872262202872,p0004,true⟩)
      1192131432583702672484 1192132361481202414917 22874385582456 22874390979786 = true := by decide +kernel

end Psi094.Range32.Chunks.C0004
