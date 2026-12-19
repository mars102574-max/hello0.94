import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0943
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3051356160,3053453312]. -/
theorem ok :
    finalOK (runWide bank 1455 ⟨3354988836581625062845,3354990571774341580667,24012068446590,24012077685969,p0943,true⟩)
      3357294895745526943496 3357296632018320883608 24012823862811 24012833106286 = true := by decide +kernel

end Psi094.Range32.Chunks.C0943
