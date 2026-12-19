import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0625
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2384461824,2386558976]. -/
theorem ok :
    finalOK (runWide bank 1137 ⟨2621744370201635087105,2621745795318446448362,23740915641918,23740923578769,p0625,true⟩)
      2624049149572428305063 2624050575567504710508 23741882243461 23741890184408 = true := by decide +kernel

end Psi094.Range32.Chunks.C0625
