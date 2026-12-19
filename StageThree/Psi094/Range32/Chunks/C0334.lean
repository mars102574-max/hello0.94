import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0334
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1774190592,1776287744]. -/
theorem ok :
    finalOK (runWide bank 846 ⟨1950739943980110779363,1950741124707654578960,23415868553629,23415875298544,p0334,true⟩)
      1953047594982917579154 1953048776504027168552 23417167443434 23417174192445 = true := by decide +kernel

end Psi094.Range32.Chunks.C0334
