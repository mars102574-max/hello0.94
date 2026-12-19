import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0287
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1675624448,1677721600]. -/
theorem ok :
    finalOK (runWide bank 799 ⟨1842361300320979996167,1842362444016693223677,23353022295963,23353028848366,p0287,true⟩)
      1844669580970428538564 1844670725448850406284 23354397543490 23354404099989 = true := by decide +kernel

end Psi094.Range32.Chunks.C0287
