import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0223
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1541406720,1543503872]. -/
theorem ok :
    finalOK (runWide bank 735 ⟨1694801892825530010154,1694802986867771782068,23261223684500,23261229974759,p0223,true⟩)
      1697106386325397696930 1697107481135625260740 23262718600397 23262724894752 = true := by decide +kernel

end Psi094.Range32.Chunks.C0223
