import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0121
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1327497216,1329594368]. -/
theorem ok :
    finalOK (runWide bank 633 ⟨1459587563259562530242,1459588579531357925209,23096956799363,23096962671829,p0121,true⟩)
      1461892472016560902372 1461893489043784590470 23098692411729 23098698288291 = true := by decide +kernel

end Psi094.Range32.Chunks.C0121
