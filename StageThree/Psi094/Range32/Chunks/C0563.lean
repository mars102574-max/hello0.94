import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0563
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2254438400,2256535552]. -/
theorem ok :
    finalOK (runWide bank 1075 ⟨2478774941109876640532,2478776311539039769513,23679263349219,23679271032118,p0563,true⟩)
      2481077408436820155644 2481078779743936213947 23680285673212 23680293360207 = true := by decide +kernel

end Psi094.Range32.Chunks.C0563
