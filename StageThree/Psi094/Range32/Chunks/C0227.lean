import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0227
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1549795328,1551892480]. -/
theorem ok :
    finalOK (runWide bank 739 ⟨1704028629348450205628,1704029726470459988982,23267191191516,23267197498159,p0227,true⟩)
      1706340868615714611144 1706341966510289410261 23268678021303 23268684332042 = true := by decide +kernel

end Psi094.Range32.Chunks.C0227
