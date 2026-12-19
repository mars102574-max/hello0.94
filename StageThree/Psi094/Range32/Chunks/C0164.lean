import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0164
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1417674752,1419771904]. -/
theorem ok :
    finalOK (runWide bank 676 ⟨1558738813389723092909,1558739862287036171603,23169219521341,23169225569935,p0164,true⟩)
      1561051692297573197504 1561052741957576561979 23170844813578 23170850866268 = true := by decide +kernel

end Psi094.Range32.Chunks.C0164
