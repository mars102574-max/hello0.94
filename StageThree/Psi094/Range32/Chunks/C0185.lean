import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0185
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1461714944,1463812096]. -/
theorem ok :
    finalOK (runWide bank 697 ⟨1607168259171390672839,1607169324067584418778,23202856097764,23202862232374,p0185,true⟩)
      1609476952213382943003 1609478017873742232977 23204432456312 23204438595018 = true := by decide +kernel

end Psi094.Range32.Chunks.C0185
