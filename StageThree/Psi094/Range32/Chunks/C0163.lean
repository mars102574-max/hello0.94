import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0163
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1415577600,1417674752]. -/
theorem ok :
    finalOK (runWide bank 675 ⟨1556436920240489902688,1556437968378706133914,23167591823042,23167597867540,p0163,true⟩)
      1558738813389723092909 1558739862287036171603 23169219521341 23169225569935 = true := by decide +kernel

end Psi094.Range32.Chunks.C0163
