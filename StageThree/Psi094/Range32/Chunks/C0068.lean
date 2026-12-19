import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0068
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1216348160,1218445312]. -/
theorem ok :
    finalOK (runWide bank 580 ⟨1337383068747331796074,1337384045064532017540,23000813065823,23000818721201,p0068,true⟩)
      1339687327400697589188 1339688304469944494810 23002707141180 23002712800654 = true := by decide +kernel

end Psi094.Range32.Chunks.C0068
