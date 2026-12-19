import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0364
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1837105152,1839202304]. -/
theorem ok :
    finalOK (runWide bank 876 ⟨2019925592474973363648,2019926797148155530824,23454182884836,23454189752631,p0364,true⟩)
      2022229124500293090781 2022230329970957268413 23455437317373 23455444189264 = true := by decide +kernel

end Psi094.Range32.Chunks.C0364
