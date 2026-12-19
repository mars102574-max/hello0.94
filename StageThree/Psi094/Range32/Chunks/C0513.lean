import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0513
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2149580800,2151677952]. -/
theorem ok :
    finalOK (runWide bank 1025 ⟨2363482874277891007334,2363484201817181685569,23626895859136,23626903337235,p0513,true⟩)
      2365790033876939952995 2365791362257072618674 23627968028453 23627975510648 = true := by decide +kernel

end Psi094.Range32.Chunks.C0513
