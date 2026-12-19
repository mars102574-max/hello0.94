import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0394
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1900019712,1902116864]. -/
theorem ok :
    finalOK (runWide bank 906 ⟨2089089760047232636286,2089090988855423926701,23491206919881,23491213910556,p0394,true⟩)
      2091391334980912926532 2091392564606665743297 23492419837710 23492426832481 = true := by decide +kernel

end Psi094.Range32.Chunks.C0394
