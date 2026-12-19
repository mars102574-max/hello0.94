import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0225
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1545601024,1547698176]. -/
theorem ok :
    finalOK (runWide bank 737 ⟨1699412784328620843169,1699413879908921568190,23264211486532,23264217784983,p0225,true⟩)
      1701724971931055789206 1701726068283099270870 23265702348413 23265708650960 = true := by decide +kernel

end Psi094.Range32.Chunks.C0225
