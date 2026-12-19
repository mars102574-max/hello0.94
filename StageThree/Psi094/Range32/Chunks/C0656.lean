import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0656
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2449473536,2451570688]. -/
theorem ok :
    finalOK (runWide bank 1168 ⟨2693215509293422169969,2693216962371195817076,23770492074644,23770500138471,p0656,true⟩)
      2695515242969412790222 2695516696935101485767 23771433032421 23771441100344 = true := by decide +kernel

end Psi094.Range32.Chunks.C0656
