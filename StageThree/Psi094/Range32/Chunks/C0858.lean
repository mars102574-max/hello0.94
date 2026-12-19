import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0858
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2873098240,2875195392]. -/
theorem ok :
    finalOK (runWide bank 1370 ⟨3159017338814822111217,3159018985623401519505,23945883362162,23945892253381,p0858,true⟩)
      3161323784987587527929 3161325432863215998039 23946685630357 23946694525672 = true := by decide +kernel

end Psi094.Range32.Chunks.C0858
