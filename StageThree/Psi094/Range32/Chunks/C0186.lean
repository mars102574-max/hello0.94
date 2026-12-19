import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0186
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1463812096,1465909248]. -/
theorem ok :
    finalOK (runWide bank 698 ⟨1609476952213382943003,1609478017873742232977,23204432456312,23204438595018,p0186,true⟩)
      1611778654606014907701 1611779721028805864092 23206006558074 23206012700876 = true := by decide +kernel

end Psi094.Range32.Chunks.C0186
