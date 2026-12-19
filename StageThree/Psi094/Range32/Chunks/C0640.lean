import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0640
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2415919104,2418016256]. -/
theorem ok :
    finalOK (runWide bank 1152 ⟨2656315562711217618645,2656317001272179700252,23755326191140,23755334189431,p0640,true⟩)
      2658621336545324785794 2658622776024938809870 23756280212146 23756288214533 = true := by decide +kernel

end Psi094.Range32.Chunks.C0640
