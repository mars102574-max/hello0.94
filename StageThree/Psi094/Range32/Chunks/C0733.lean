import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0733
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2610954240,2613051392]. -/
theorem ok :
    finalOK (runWide bank 1245 ⟨2870794166260753152865,2870795690632616147871,23840687637020,23840696016239,p0733,true⟩)
      2873098852378632309030 2873100377671012120600 23841570422192 23841578805507 = true := by decide +kernel

end Psi094.Range32.Chunks.C0733
