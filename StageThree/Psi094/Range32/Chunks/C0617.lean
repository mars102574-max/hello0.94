import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0617
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2367684608,2369781760]. -/
theorem ok :
    finalOK (runWide bank 1129 ⟨2603294377760806875988,2603295795704354865740,23733152084851,23733159988934,p0617,true⟩)
      2605602924975435400329 2605604343841475457489 23734125532643 23734133440822 = true := by decide +kernel

end Psi094.Range32.Chunks.C0617
