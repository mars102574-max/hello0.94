import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0140
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1367343104,1369440256]. -/
theorem ok :
    finalOK (runWide bank 652 ⟨1503417703356412432238,1503418734026734398916,23129473866553,23129479816843,p0140,true⟩)
      1505720476578173969758 1505721508005134663410 23131158939850 23131164894236 = true := by decide +kernel

end Psi094.Range32.Chunks.C0140
