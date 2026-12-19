import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0261
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1621098496,1623195648]. -/
theorem ok :
    finalOK (runWide bank 773 ⟨1782418198002177253687,1782419321440202278944,23316648409340,23316654855247,p0261,true⟩)
      1784725940200269711619 1784727064415353363380 23318069883797 23318076333800 = true := by decide +kernel

end Psi094.Range32.Chunks.C0261
