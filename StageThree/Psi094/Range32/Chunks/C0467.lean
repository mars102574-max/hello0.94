import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0467
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2053111808,2055208960]. -/
theorem ok :
    finalOK (runWide bank 979 ⟨2257425525301152545042,2257426814183783920514,23576410502162,23576417791845,p0467,true⟩)
      2259731105643894266712 2259732395364530476868 23577533023617 23577540317396 = true := by decide +kernel

end Psi094.Range32.Chunks.C0467
