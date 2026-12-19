import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0890
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2940207104,2942304256]. -/
theorem ok :
    finalOK (runWide bank 1402 ⟨3232802580844962030763,3232804260349526335331,23971269966806,23971278989097,p0890,true⟩)
      3235110476473713706083 3235112156920813030694 23972053930069 23972062956456 = true := by decide +kernel

end Psi094.Range32.Chunks.C0890
