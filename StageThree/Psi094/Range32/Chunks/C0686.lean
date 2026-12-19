import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0686
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2512388096,2514485248]. -/
theorem ok :
    finalOK (runWide bank 1198 ⟨2762385495613291603208,2762386976295617976429,23798376300737,23798384487444,p0686,true⟩)
      2764697766550306031070 2764699248158607730283 23799293705054 23799301895857 = true := by decide +kernel

end Psi094.Range32.Chunks.C0686
