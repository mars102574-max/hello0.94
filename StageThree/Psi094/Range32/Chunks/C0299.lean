import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0299
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1700790272,1702887424]. -/
theorem ok :
    finalOK (runWide bank 811 ⟨1870036777837696186987,1870037930942182288913,23369412814140,23369419415695,p0299,true⟩)
      1872341033572845153770 1872342187462595687925 23370767725232 23370774330883 = true := by decide +kernel

end Psi094.Range32.Chunks.C0299
