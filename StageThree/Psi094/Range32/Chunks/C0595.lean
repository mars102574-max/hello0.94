import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0595
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2321547264,2323644416]. -/
theorem ok :
    finalOK (runWide bank 1107 ⟨2552581567484880604070,2552582965936035002536,23711515247648,23711523061619,p0595,true⟩)
      2554886268293102620147 2554887667638643007678 23712508032616 23712515850683 = true := by decide +kernel

end Psi094.Range32.Chunks.C0595
