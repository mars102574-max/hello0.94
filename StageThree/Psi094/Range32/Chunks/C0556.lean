import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0556
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2239758336,2241855488]. -/
theorem ok :
    finalOK (runWide bank 1068 ⟨2462625017232948866260,2462626381605753087175,23672080341214,23672087995441,p0556,true⟩)
      2464934906160729621760 2464936271389404538026 23673109362719 23673117021042 = true := by decide +kernel

end Psi094.Range32.Chunks.C0556
