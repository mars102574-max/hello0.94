import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0485
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2090860544,2092957696]. -/
theorem ok :
    finalOK (runWide bank 997 ⟨2298921605384264094849,2298922909302390826019,23596442608462,23596449971873,p0485,true⟩)
      2301225777035878484194 2301227081786123970036 23597544873830 23597552241337 = true := by decide +kernel

end Psi094.Range32.Chunks.C0485
