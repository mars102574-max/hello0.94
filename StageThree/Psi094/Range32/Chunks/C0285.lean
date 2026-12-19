import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0285
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1671430144,1673527296]. -/
theorem ok :
    finalOK (runWide bank 797 ⟨1837752588839415789989,1837753730972829227964,23350266629711,23350273173922,p0285,true⟩)
      1840058106372789004188 1840059249287720494359 23351645326142 23351651874449 = true := by decide +kernel

end Psi094.Range32.Chunks.C0285
