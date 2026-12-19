import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0060
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1199570944,1201668096]. -/
theorem ok :
    finalOK (runWide bank 572 ⟨1318939379189607728968,1318940349488249709521,22985541841224,22985547463834,p0060,true⟩)
      1321243415942475444542 1321244386992890587930 22987462384086 22987468010792 = true := by decide +kernel

end Psi094.Range32.Chunks.C0060
