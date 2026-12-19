import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0051
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1180696576,1182793728]. -/
theorem ok :
    finalOK (runWide bank 563 ⟨1298194253267366321604,1298195216797884570492,22968104304178,22968109889924,p0051,true⟩)
      1300494020918399618993 1300494985199172455807 22970055521304 22970061111146 = true := by decide +kernel

end Psi094.Range32.Chunks.C0051
