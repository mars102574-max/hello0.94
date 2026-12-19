import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0079
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1239416832,1241513984]. -/
theorem ok :
    finalOK (runWide bank 591 ⟨1362739248317253924466,1362740232912967708990,23021470573419,23021476273853,p0079,true⟩)
      1365042340129609699622 1365043325477388359136 23023329424842 23023335129372 = true := by decide +kernel

end Psi094.Range32.Chunks.C0079
