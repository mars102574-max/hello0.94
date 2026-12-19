import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0677
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2493513728,2495610880]. -/
theorem ok :
    finalOK (runWide bank 1189 ⟨2741636743396781008209,2741638215726634278342,23790085032947,23790093182790,p0677,true⟩)
      2743944557272501500357 2743946030542873369616 23791009378553 23791017532492 = true := by decide +kernel

end Psi094.Range32.Chunks.C0677
