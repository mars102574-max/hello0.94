import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0591
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2313158656,2315255808]. -/
theorem ok :
    finalOK (runWide bank 1103 ⟨2543359403944926148392,2543360798888793623684,23707535119190,23707542916777,p0591,true⟩)
      2545671209826677950000 2545672605639182657553 23708531502847 23708539304530 = true := by decide +kernel

end Psi094.Range32.Chunks.C0591
