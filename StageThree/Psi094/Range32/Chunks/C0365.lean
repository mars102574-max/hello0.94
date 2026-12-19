import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0365
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1839202304,1841299456]. -/
theorem ok :
    finalOK (runWide bank 877 ⟨2022229124500293090781,2022230329970957268413,23455437317373,23455444189264,p0365,true⟩)
      2024535559262437568728 2024536765534353659889 23456690320351 23456697196338 = true := by decide +kernel

end Psi094.Range32.Chunks.C0365
