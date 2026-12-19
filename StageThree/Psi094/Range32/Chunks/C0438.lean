import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0438
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1992294400,1994391552]. -/
theorem ok :
    finalOK (runWide bank 950 ⟨2190542841293443083473,2190544106167608194255,23543348621156,23543355792055,p0438,true⟩)
      2192849463321104440802 2192850729027670271133 23544505391132 23544512566127 = true := by decide +kernel

end Psi094.Range32.Chunks.C0438
