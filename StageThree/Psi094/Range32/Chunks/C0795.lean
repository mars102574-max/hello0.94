import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0795
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2740977664,2743074816]. -/
theorem ok :
    finalOK (runWide bank 1307 ⟨3013741917859908530139,3013743502010150670699,23894122559602,23894131192773,p0795,true⟩)
      3016046510574631211386 3016048095742395771544 23894963484073 23894972121340 = true := by decide +kernel

end Psi094.Range32.Chunks.C0795
