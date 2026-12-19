import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0150
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1388314624,1390411776]. -/
theorem ok :
    finalOK (runWide bank 662 ⟨1526460831763371890102,1526461870027978949149,23146209503051,23146215494301,p0150,true⟩)
      1528770235197089213782 1528771274221546066095 23147869141197 23147875136543 = true := by decide +kernel

end Psi094.Range32.Chunks.C0150
