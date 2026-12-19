import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0078
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1237319680,1239416832]. -/
theorem ok :
    finalOK (runWide bank 590 ⟨1360436262280596218396,1360437246124326393196,23019608573923,23019614270261,p0078,true⟩)
      1362739248317253924466 1362740232912967708990 23021470573419 23021476273853 = true := by decide +kernel

end Psi094.Range32.Chunks.C0078
