import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0233
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1562378240,1564475392]. -/
theorem ok :
    finalOK (runWide bank 745 ⟨1717858579819066045902,1717859681563352764880,23276082160053,23276088491272,p0233,true⟩)
      1720163846182130473963 1720164948697286466024 23277557023368 23277563358683 = true := by decide +kernel

end Psi094.Range32.Chunks.C0233
