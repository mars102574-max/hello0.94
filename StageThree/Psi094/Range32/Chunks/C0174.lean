import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0174
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1438646272,1440743424]. -/
theorem ok :
    finalOK (runWide bank 686 ⟨1581795563603217502220,1581796620109692535935,23185365332429,23185371421983,p0174,true⟩)
      1584102247003180849804 1584103304271649154724 23186966949533 23186973043183 = true := by decide +kernel

end Psi094.Range32.Chunks.C0174
