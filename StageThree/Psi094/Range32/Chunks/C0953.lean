import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0953
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3072327680,3074424832]. -/
theorem ok :
    finalOK (runWide bank 1465 ⟨3378060039527576207523,3378061785265905141254,24019599354514,24019608634853,p0953,true⟩)
      3380372106108936498796 3380373852937253674516 24020349616052 24020358900487 = true := by decide +kernel

end Psi094.Range32.Chunks.C0953
