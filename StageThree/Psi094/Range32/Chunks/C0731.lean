import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0731
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2606759936,2608857088]. -/
theorem ok :
    finalOK (runWide bank 1243 ⟨2866186611581483834471,2866188134087727049258,23838919937485,23838928308512,p0731,true⟩)
      2868488981369257213205 2868490504847680574256 23839804142500 23839812517623 = true := by decide +kernel

end Psi094.Range32.Chunks.C0731
