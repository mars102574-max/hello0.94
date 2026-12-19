import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0780
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2709520384,2711617536]. -/
theorem ok :
    finalOK (runWide bank 1292 ⟨2979163524980333335688,2979165094594641598846,23881430898333,23881439470064,p0780,true⟩)
      2981473652721872459880 2981475223345046258612 23882281582117 23882290157944 = true := by decide +kernel

end Psi094.Range32.Chunks.C0780
