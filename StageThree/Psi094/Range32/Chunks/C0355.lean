import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0355
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1818230784,1820327936]. -/
theorem ok :
    finalOK (runWide bank 867 ⟨1999174011368155198677,1999175208825325163961,23442828119422,23442834950353,p0355,true⟩)
      2001476335121515598003 2001477533378084206271 23444095566277 23444102401304 = true := by decide +kernel

end Psi094.Range32.Chunks.C0355
