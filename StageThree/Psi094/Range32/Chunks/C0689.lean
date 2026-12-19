import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0689
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2518679552,2520776704]. -/
theorem ok :
    finalOK (runWide bank 1201 ⟨2769312055999013267325,2769313539456805101252,23801126220478,23801134419473,p0689,true⟩)
      2771617465474365877633 2771618949835113252623 23802041334138 23802049537229 = true := by decide +kernel

end Psi094.Range32.Chunks.C0689
