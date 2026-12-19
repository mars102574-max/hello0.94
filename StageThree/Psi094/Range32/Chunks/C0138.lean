import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0138
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1363148800,1365245952]. -/
theorem ok :
    finalOK (runWide bank 650 ⟨1498805946162463442699,1498806975317782456363,23126095952625,23126101894723,p0138,true⟩)
      1501113016456464201843 1501114046369765877587 23127786206794 23127792152988 = true := by decide +kernel

end Psi094.Range32.Chunks.C0138
