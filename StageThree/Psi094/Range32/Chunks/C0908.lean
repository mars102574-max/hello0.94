import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0908
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2977955840,2980052992]. -/
theorem ok :
    finalOK (runWide bank 1420 ⟨3274298583784446613737,3274300282247216650441,23985296486671,23985305582690,p0908,true⟩)
      3276602644399438282204 3276604343978083403122 23986070515827 23986079615942 = true := by decide +kernel

end Psi094.Range32.Chunks.C0908
