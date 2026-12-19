import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0414
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1941962752,1944059904]. -/
theorem ok :
    finalOK (runWide bank 926 ⟨2135191929938384475908,2135193175002795470016,23515214639366,23515221711961,p0414,true⟩)
      2137497313899819807190 2137498559783121605847 23516401374328 23516408451019 = true := by decide +kernel

end Psi094.Range32.Chunks.C0414
