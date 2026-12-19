import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0888
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2936012800,2938109952]. -/
theorem ok :
    finalOK (runWide bank 1400 ⟨3228187711021043954081,3228189388541156129964,23969700361367,23969709375466,p0888,true⟩)
      3230492255649537613837 3230493934160427831937 23970485444174 23970494462369 = true := by decide +kernel

end Psi094.Range32.Chunks.C0888
