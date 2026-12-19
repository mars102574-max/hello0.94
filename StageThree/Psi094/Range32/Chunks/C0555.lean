import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0555
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2237661184,2239758336]. -/
theorem ok :
    finalOK (runWide bank 1067 ⟨2460322294700240255265,2460323658209476012604,23671050355756,23671058005887,p0555,true⟩)
      2462625017232948866260 2462626381605753087175 23672080341214 23672087995441 = true := by decide +kernel

end Psi094.Range32.Chunks.C0555
