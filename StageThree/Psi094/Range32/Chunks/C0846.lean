import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0846
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2847932416,2850029568]. -/
theorem ok :
    finalOK (runWide bank 1358 ⟨3131335341273961622826,3131336976085982310503,23936210204183,23936219046250,p0846,true⟩)
      3133642902764505097383 3133644538591364471013 23937019559058 23937028405221 = true := by decide +kernel

end Psi094.Range32.Chunks.C0846
