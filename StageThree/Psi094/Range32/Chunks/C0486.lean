import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0486
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2092957696,2095054848]. -/
theorem ok :
    finalOK (runWide bank 998 ⟨2301225777035878484194,2301227081786123970036,23597544873830,23597552241337,p0486,true⟩)
      2303534095511789443658 2303535401115249071543 23598646035272 23598653406875 = true := by decide +kernel

end Psi094.Range32.Chunks.C0486
