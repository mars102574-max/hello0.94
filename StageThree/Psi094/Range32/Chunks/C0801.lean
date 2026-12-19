import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0801
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2753560576,2755657728]. -/
theorem ok :
    finalOK (runWide bank 1313 ⟨3027565641725721265537,3027567231776552152164,23899158486049,23899167143796,p0801,true⟩)
      3029869405623227840960 3029870996623663119088 23899995569206 23900004231049 = true := by decide +kernel

end Psi094.Range32.Chunks.C0801
