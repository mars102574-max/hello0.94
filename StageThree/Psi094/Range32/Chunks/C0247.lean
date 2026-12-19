import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0247
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1591738368,1593835520]. -/
theorem ok :
    finalOK (runWide bank 759 ⟨1750143485760033917995,1750144598347753033422,23296552360138,23296558748701,p0247,true⟩)
      1752446992055083018659 1752448105415067332445 23298000036967 23298006429626 = true := by decide +kernel

end Psi094.Range32.Chunks.C0247
