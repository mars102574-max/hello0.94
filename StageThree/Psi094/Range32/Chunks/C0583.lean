import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0583
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2296381440,2298478592]. -/
theorem ok :
    finalOK (runWide bank 1095 ⟨2524918126417094523924,2524919514352616536953,23699531376460,23699539141279,p0583,true⟩)
      2527220987454404829247 2527222376265077910745 23700535036333 23700542805248 = true := by decide +kernel

end Psi094.Range32.Chunks.C0583
