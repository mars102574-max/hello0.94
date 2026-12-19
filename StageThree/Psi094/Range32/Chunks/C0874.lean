import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0874
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2906652672,2908749824]. -/
theorem ok :
    finalOK (runWide bank 1386 ⟨3195906078501831594865,3195907741699937704470,23958649932187,23958658888942,p0874,true⟩)
      3198210567252742214599 3198212231530257358943 23959442942294 23959451903145 = true := by decide +kernel

end Psi094.Range32.Chunks.C0874
