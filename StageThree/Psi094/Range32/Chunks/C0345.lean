import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0345
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1797259264,1799356416]. -/
theorem ok :
    finalOK (runWide bank 857 ⟨1976121310431619571372,1976122499913243657745,23430072639435,23430079429406,p0345,true⟩)
      1978429516877694030215 1978430707159974150613 23431354867054 23431361661121 = true := by decide +kernel

end Psi094.Range32.Chunks.C0345
