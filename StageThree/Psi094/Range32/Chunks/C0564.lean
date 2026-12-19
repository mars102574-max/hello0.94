import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0564
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2256535552,2258632704]. -/
theorem ok :
    finalOK (runWide bank 1076 ⟨2481077408436820155644,2481078779743936213947,23680285673212,23680293360207,p0564,true⟩)
      2483377180713330105260 2483378552897840680115 23681307047526 23681314738617 = true := by decide +kernel

end Psi094.Range32.Chunks.C0564
