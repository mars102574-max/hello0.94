import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0430
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1975517184,1977614336]. -/
theorem ok :
    finalOK (runWide bank 942 ⟨2172096468158903704452,2172097726309770359586,23534050385840,23534057523971,p0430,true⟩)
      2174402017131839168191 2174403276189640219063 23535216974579 23535224116806 = true := by decide +kernel

end Psi094.Range32.Chunks.C0430
