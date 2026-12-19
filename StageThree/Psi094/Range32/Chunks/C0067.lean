import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0067
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1214251008,1216348160]. -/
theorem ok :
    finalOK (runWide bank 579 ⟨1335077182800504566144,1335078158365156380469,22998915721984,22998921373266,p0067,true⟩)
      1337383068747331796074 1337384045064532017540 23000813065823 23000818721201 = true := by decide +kernel

end Psi094.Range32.Chunks.C0067
