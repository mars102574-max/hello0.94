import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0893
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2946498560,2948595712]. -/
theorem ok :
    finalOK (runWide bank 1405 ⟨3239719514024169965159,3239721196514257468214,23973620181638,23973629216217,p0893,true⟩)
      3242027641841874205138 3242029325502286780921 23974402471540 23974411510215 = true := by decide +kernel

end Psi094.Range32.Chunks.C0893
