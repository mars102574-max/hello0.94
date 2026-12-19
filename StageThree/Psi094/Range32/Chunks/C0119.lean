import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0119
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1323302912,1325400064]. -/
theorem ok :
    finalOK (runWide bank 631 ⟨1454977492243335469468,1454978507004491373803,23093477333764,23093483198038,p0119,true⟩)
      1457281707697525820505 1457282723213708438576 23095218442939 23095224311309 = true := by decide +kernel

end Psi094.Range32.Chunks.C0119
