import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0262
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1623195648,1625292800]. -/
theorem ok :
    finalOK (runWide bank 774 ⟨1784725940200269711619,1784727064415353363380,23318069883797,23318076333800,p0262,true⟩)
      1787029567445890079388 1787030692436078405187 23319489522913 23319495977012 = true := by decide +kernel

end Psi094.Range32.Chunks.C0262
