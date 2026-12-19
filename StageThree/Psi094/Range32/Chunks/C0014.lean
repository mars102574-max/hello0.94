import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0014
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1103101952,1105199104]. -/
theorem ok :
    finalOK (runWide bank 526 ⟨1212890232174766265195,1212891167852764939284,22893361311521,22893366745715,p0014,true⟩)
      1215198709156078859030 1215199645587853646236 22895449651674 22895455089964 = true := by decide +kernel

end Psi094.Range32.Chunks.C0014
