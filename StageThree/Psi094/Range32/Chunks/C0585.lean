import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0585
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2300575744,2302672896]. -/
theorem ok :
    finalOK (runWide bank 1097 ⟨2529530120127616054632,2529531509828823086961,23701537780870,23701545553881,p0585,true⟩)
      2531830794003806289699 2531832184592920258633 23702539611743 23702547388850 = true := by decide +kernel

end Psi094.Range32.Chunks.C0585
