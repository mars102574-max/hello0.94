import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0188
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1468006400,1470103552]. -/
theorem ok :
    finalOK (runWide bank 700 ⟨1614081557371415944892,1614082624556749638679,23207578409507,23207584556405,p0188,true⟩)
      1616382794139923366927 1616383862088064451286 23209148017030 23209154168024 = true := by decide +kernel

end Psi094.Range32.Chunks.C0188
