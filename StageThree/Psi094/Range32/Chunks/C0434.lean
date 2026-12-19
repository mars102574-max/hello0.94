import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0434
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1983905792,1986002944]. -/
theorem ok :
    finalOK (runWide bank 946 ⟨2181318277140963416486,2181319538722707714265,23538709332554,23538716487069,p0434,true⟩)
      2183624244667634131226 2183625507075363108648 23539870991164 23539878149775 = true := by decide +kernel

end Psi094.Range32.Chunks.C0434
