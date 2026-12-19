import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0939
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3042967552,3045064704]. -/
theorem ok :
    finalOK (runWide bank 1451 ⟨3345768363421336568416,3345770094362172292986,24009041580875,24009050803870,p0939,true⟩)
      3348074192087188651884 3348075924045079975125 24009799078855 24009808305946 = true := by decide +kernel

end Psi094.Range32.Chunks.C0939
