import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0202
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1497366528,1499463680]. -/
theorem ok :
    finalOK (runWide bank 714 ⟨1646386957117505548145,1646388035016933205697,23229351593338,23229357797580,p0202,true⟩)
      1648690432635116372069 1648691511300139898030 23230890445677 23230896654015 = true := by decide +kernel

end Psi094.Range32.Chunks.C0202
