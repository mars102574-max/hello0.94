import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0300
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1702887424,1704984576]. -/
theorem ok :
    finalOK (runWide bank 812 ⟨1872341033572845153770,1872342187462595687925,23370767725232,23370774330883,p0300,true⟩)
      1874648916921562155809 1874650071596797516530 23372120968735 23372127578482 = true := by decide +kernel

end Psi094.Range32.Chunks.C0300
