import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0215
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1524629504,1526726656]. -/
theorem ok :
    finalOK (runWide bank 727 ⟨1676357747748054747624,1676358835639759836681,23249190617850,23249196875341,p0215,true⟩)
      1678662604046092604922 1678663692705074095173 23250701972732 23250708234319 = true := by decide +kernel

end Psi094.Range32.Chunks.C0215
