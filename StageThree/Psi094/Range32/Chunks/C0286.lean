import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0286
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1673527296,1675624448]. -/
theorem ok :
    finalOK (runWide bank 798 ⟨1840058106372789004188,1840059249287720494359,23351645326142,23351651874449,p0286,true⟩)
      1842361300320979996167 1842362444016693223677 23353022295963 23353028848366 = true := by decide +kernel

end Psi094.Range32.Chunks.C0286
