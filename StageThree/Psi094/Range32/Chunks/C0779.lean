import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0779
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2707423232,2709520384]. -/
theorem ok :
    finalOK (runWide bank 1291 ⟨2976859879737661453481,2976861448412150253079,23880579555868,23880588123503,p0779,true⟩)
      2979163524980333335688 2979165094594641598846 23881430898333 23881439470064 = true := by decide +kernel

end Psi094.Range32.Chunks.C0779
