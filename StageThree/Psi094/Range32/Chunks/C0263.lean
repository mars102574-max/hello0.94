import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0263
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1625292800,1627389952]. -/
theorem ok :
    finalOK (runWide bank 775 ⟨1787029567445890079388,1787030692436078405187,23319489522913,23319495977012,p0263,true⟩)
      1789332903348299720049 1789334029112916641695 23320907331408 23320913789603 = true := by decide +kernel

end Psi094.Range32.Chunks.C0263
