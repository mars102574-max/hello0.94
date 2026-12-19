import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0685
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2510290944,2512388096]. -/
theorem ok :
    finalOK (runWide bank 1197 ⟨2760080750712384843155,2760082230450424069403,23797458130321,23797466312932,p0685,true⟩)
      2762385495613291603208 2762386976295617976429 23798376300737 23798384487444 = true := by decide +kernel

end Psi094.Range32.Chunks.C0685
