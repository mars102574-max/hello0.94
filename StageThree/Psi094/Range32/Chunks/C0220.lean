import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0220
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1535115264,1537212416]. -/
theorem ok :
    finalOK (runWide bank 732 ⟨1687889499609674981074,1687890591344774079684,23256726702849,23256732980820,p0220,true⟩)
      1690194699377861607745 1690195791881910452336 23258227741288 23258234023355 = true := by decide +kernel

end Psi094.Range32.Chunks.C0220
