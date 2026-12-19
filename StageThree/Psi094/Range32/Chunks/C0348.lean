import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0348
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1803550720,1805647872]. -/
theorem ok :
    finalOK (runWide bank 860 ⟨1983038747330287661322,1983039939212733539710,23433914845055,23433921647314,p0348,true⟩)
      1985341958457838811840 1985343151138067389613 23435192602370 23435199408725 = true := by decide +kernel

end Psi094.Range32.Chunks.C0348
