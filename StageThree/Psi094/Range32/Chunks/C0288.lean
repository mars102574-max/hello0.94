import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0288
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1677721600,1679818752]. -/
theorem ok :
    finalOK (runWide bank 800 ⟨1844669580970428538564,1844670725448850406284,23354397543490,23354404099989,p0288,true⟩)
      1846978417769624601202 1846979563031160254646 23355771073024 23355777633619 = true := by decide +kernel

end Psi094.Range32.Chunks.C0288
