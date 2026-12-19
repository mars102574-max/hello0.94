import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0643
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2422210560,2424307712]. -/
theorem ok :
    finalOK (runWide bank 1155 ⟨2663234967161972367964,2663236408481344774236,23758185774391,23758193784970,p0643,true⟩)
      2665542990386781525393 2665544432592282583585 23759137318486 23759145333161 = true := by decide +kernel

end Psi094.Range32.Chunks.C0643
