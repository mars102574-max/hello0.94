import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0450
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2017460224,2019557376]. -/
theorem ok :
    finalOK (runWide bank 962 ⟨2218232248922138110967,2218233523711303753239,23557150179877,23557157399928,p0450,true⟩)
      2220537218831201416004 2220538494451778844961 23558292527743 23558299751890 = true := by decide +kernel

end Psi094.Range32.Chunks.C0450
