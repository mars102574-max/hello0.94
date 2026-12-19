import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0015
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1105199104,1107296256]. -/
theorem ok :
    finalOK (runWide bank 527 ⟨1215198709156078859030,1215199645587853646236,22895449651674,22895455089964,p0015,true⟩)
      1217503092250893483644 1217504029435062128509 22897534032873 22897539475259 = true := by decide +kernel

end Psi094.Range32.Chunks.C0015
