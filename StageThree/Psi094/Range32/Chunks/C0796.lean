import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0796
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2743074816,2745171968]. -/
theorem ok :
    finalOK (runWide bank 1308 ⟨3016046510574631211386,3016048095742395771544,23894963484073,23894972121340,p0796,true⟩)
      3018347289550922852411 3018348875735463019088 23895803765879 23895812407242 = true := by decide +kernel

end Psi094.Range32.Chunks.C0796
