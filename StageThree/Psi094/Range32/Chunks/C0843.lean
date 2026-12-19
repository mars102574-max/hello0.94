import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0843
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2841640960,2843738112]. -/
theorem ok :
    finalOK (runWide bank 1355 ⟨3124415674575679275502,3124417306391127021734,23933778558773,23933787388552,p0843,true⟩)
      3126722834111793386537 3126724466939948876911 23934589704918 23934598538793 = true := by decide +kernel

end Psi094.Range32.Chunks.C0843
