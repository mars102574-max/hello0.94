import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0445
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2006974464,2009071616]. -/
theorem ok :
    finalOK (runWide bank 957 ⟨2206695405457180766878,2206696676115951408440,23551420569573,23551427769144,p0445,true⟩)
      2208997754144169497470 2208999025626597045426 23552568882713 23552576086380 = true := by decide +kernel

end Psi094.Range32.Chunks.C0445
