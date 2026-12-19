import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0927
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3017801728,3019898880]. -/
theorem ok :
    finalOK (runWide bank 1439 ⟨3318097607338266621589,3318099325578113980657,23999910663711,23999919837554,p0927,true⟩)
      3320401995371081554824 3320403714678901424730 24000674476400 24000683654339 = true := by decide +kernel

end Psi094.Range32.Chunks.C0927
