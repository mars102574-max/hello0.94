import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0139
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1365245952,1367343104]. -/
theorem ok :
    finalOK (runWide bank 651 ⟨1501113016456464201843,1501114046369765877587,23127786206794,23127792152988,p0139,true⟩)
      1503417703356412432238 1503418734026734398916 23129473866553 23129479816843 = true := by decide +kernel

end Psi094.Range32.Chunks.C0139
