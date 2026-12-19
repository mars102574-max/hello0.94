import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0861
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2879389696,2881486848]. -/
theorem ok :
    finalOK (runWide bank 1373 ⟨3165933269022234928118,3165934919032893645482,23948288412722,23948297316229,p0861,true⟩)
      3168241786917448056457 3168243437868241873933 23949088928599 23949097836202 = true := by decide +kernel

end Psi094.Range32.Chunks.C0861
