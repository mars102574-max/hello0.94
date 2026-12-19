import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0954
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3074424832,3076521984]. -/
theorem ok :
    finalOK (runWide bank 1466 ⟨3380372106108936498796,3380373852937253674516,24020349616052,24020358900487,p0954,true⟩)
      3382677483061355414794 3382679230914386826020 24021099365989 24021108654520 = true := by decide +kernel

end Psi094.Range32.Chunks.C0954
