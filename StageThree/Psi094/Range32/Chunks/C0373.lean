import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0373
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1855979520,1858076672]. -/
theorem ok :
    finalOK (runWide bank 885 ⟨2040671713778780273825,2040672925671781638516,23465421585602,23465428490261,p0373,true⟩)
      2042979935342083255819 2042981148039593487107 23466663268361 23466670177116 = true := by decide +kernel

end Psi094.Range32.Chunks.C0373
