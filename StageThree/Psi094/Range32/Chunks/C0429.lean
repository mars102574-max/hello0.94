import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0429
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1973420032,1975517184]. -/
theorem ok :
    finalOK (runWide bank 941 ⟨2169786446641499207689,2169787703979948722459,23532882558023,23532889692058,p0429,true⟩)
      2172096468158903704452 2172097726309770359586 23534050385840 23534057523971 = true := by decide +kernel

end Psi094.Range32.Chunks.C0429
