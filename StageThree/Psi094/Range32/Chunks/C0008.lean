import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0008
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1090519040,1092616192]. -/
theorem ok :
    finalOK (runWide bank 520 ⟨1199051759582875986471,1199052690741274485152,22880747282774,22880752692392,p0008,true⟩)
      1201358268235565425796 1201359200147393278747 22882859696091 22882865109805 = true := by decide +kernel

end Psi094.Range32.Chunks.C0008
