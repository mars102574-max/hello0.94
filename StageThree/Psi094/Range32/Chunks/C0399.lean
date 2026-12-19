import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0399
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1910505472,1912602624]. -/
theorem ok :
    finalOK (runWide bank 911 ⟨2100616313506079600835,2100617546368676499568,23497258172871,23497265184026,p0399,true⟩)
      2102920079062961976849 2102921312738900674545 23498464437271 23498471452522 = true := by decide +kernel

end Psi094.Range32.Chunks.C0399
