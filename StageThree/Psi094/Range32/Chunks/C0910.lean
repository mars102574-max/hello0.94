import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0910
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2982150144,2984247296]. -/
theorem ok :
    finalOK (runWide bank 1422 ⟨3278908306486393959368,3278910007066747536130,23986844000466,23986853104677,p0910,true⟩)
      3281220291614094963796 3281221993253615861727 23987616941350 23987626049657 = true := by decide +kernel

end Psi094.Range32.Chunks.C0910
