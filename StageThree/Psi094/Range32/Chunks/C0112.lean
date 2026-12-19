import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0112
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1308622848,1310720000]. -/
theorem ok :
    finalOK (runWide bank 624 ⟨1438843683722537010724,1438844693199257533443,23081211753768,23081217589370,p0112,true⟩)
      1441149977027938797940 1441150987259791085521 23082972379049 23082978218747 = true := by decide +kernel

end Psi094.Range32.Chunks.C0112
