import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0653
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2443182080,2445279232]. -/
theorem ok :
    finalOK (runWide bank 1165 ⟨2686303592306065463654,2686305042643628887866,23767664360010,23767672411549,p0653,true⟩)
      2688610218682726565274 2688611669928025162620 23768607739823 23768615795458 = true := by decide +kernel

end Psi094.Range32.Chunks.C0653
