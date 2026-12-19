import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0512
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2147483648,2149580800]. -/
theorem ok :
    finalOK (runWide bank 1024 ⟨2361178571930409845714,2361179898622117176330,23625822643136,23625830117139,p0512,true⟩)
      2363482874277891007334 2363484201817181685569 23626895859136 23626903337235 = true := by decide +kernel

end Psi094.Range32.Chunks.C0512
