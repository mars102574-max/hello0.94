import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0540
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2206203904,2208301056]. -/
theorem ok :
    finalOK (runWide bank 1052 ⟨2425731419985968256713,2425732770576567774795,23655483657467,23655491246158,p0540,true⟩)
      2428042067692260546963 2428043419123949178132 23656528322101 23656535914888 = true := by decide +kernel

end Psi094.Range32.Chunks.C0540
