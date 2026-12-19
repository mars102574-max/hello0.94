import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0232
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1560281088,1562378240]. -/
theorem ok :
    finalOK (runWide bank 744 ⟨1715562699933429322087,1715563800909188679102,23274605315717,23274611642840,p0232,true⟩)
      1717858579819066045902 1717859681563352764880 23276082160053 23276088491272 = true := by decide +kernel

end Psi094.Range32.Chunks.C0232
