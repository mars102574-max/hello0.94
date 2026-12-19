import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0654
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2445279232,2447376384]. -/
theorem ok :
    finalOK (runWide bank 1166 ⟨2688610218682726565274,2688611669928025162620,23768607739823,23768615795458,p0654,true⟩)
      2690915141828631655719 2690916594000037501237 23769550310908 23769558370639 = true := by decide +kernel

end Psi094.Range32.Chunks.C0654
