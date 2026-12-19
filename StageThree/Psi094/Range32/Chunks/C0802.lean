import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0802
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2755657728,2757754880]. -/
theorem ok :
    finalOK (runWide bank 1314 ⟨3029869405623227840960,3029870996623663119088,23899995569206,23900004231049,p0802,true⟩)
      3032181220889373716297 3032182812879216619961 23900832015554 23900840681493 = true := by decide +kernel

end Psi094.Range32.Chunks.C0802
