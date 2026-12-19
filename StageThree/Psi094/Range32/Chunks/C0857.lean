import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0857
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2871001088,2873098240]. -/
theorem ok :
    finalOK (runWide bank 1369 ⟨3156710969974038985265,3156712615716391914009,23945080508158,23945089395281,p0857,true⟩)
      3159017338814822111217 3159018985623401519505 23945883362162 23945892253381 = true := by decide +kernel

end Psi094.Range32.Chunks.C0857
