import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0222
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1539309568,1541406720]. -/
theorem ok :
    finalOK (runWide bank 734 ⟨1692495954131655638016,1692497047404343396965,23259726733316,23259733019479,p0222,true⟩)
      1694801892825530010154 1694802986867771782068 23261223684500 23261229974759 = true := by decide +kernel

end Psi094.Range32.Chunks.C0222
