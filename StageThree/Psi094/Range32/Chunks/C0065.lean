import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0065
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1210056704,1212153856]. -/
theorem ok :
    finalOK (runWide bank 577 ⟨1330464717795473102769,1330465691854885460161,22995111183640,22995116826730,p0065,true⟩)
      1332770935454386057944 1332771910266399501256 22997015098377 22997020745563 = true := by decide +kernel

end Psi094.Range32.Chunks.C0065
