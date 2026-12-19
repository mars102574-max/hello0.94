import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0734
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2613051392,2615148544]. -/
theorem ok :
    finalOK (runWide bank 1246 ⟨2873098852378632309030,2873100377671012120600,23841570422192,23841578805507,p0734,true⟩)
      2875404648958499242457 2875406175226508290494 23842452499149 23842460886560 = true := by decide +kernel

end Psi094.Range32.Chunks.C0734
