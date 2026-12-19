import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0533
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2191523840,2193620992]. -/
theorem ok :
    finalOK (runWide bank 1045 ⟨2409600389262895312289,2409601733865076534373,23648143080671,23648150640690,p0533,true⟩)
      2411904999277877023861 2411906344754290127225 23649194739735 23649202303850 = true := by decide +kernel

end Psi094.Range32.Chunks.C0533
