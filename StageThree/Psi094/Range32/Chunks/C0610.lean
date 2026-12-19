import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0610
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2353004544,2355101696]. -/
theorem ok :
    finalOK (runWide bank 1122 ⟨2587159862639843387775,2587161274356205285615,23726313711345,23726321586756,p0610,true⟩)
      2589463474200435313281 2589464886803869055302 23727293229660 23727301109167 = true := by decide +kernel

end Psi094.Range32.Chunks.C0610
