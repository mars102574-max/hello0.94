import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0428
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1971322880,1973420032]. -/
theorem ok :
    finalOK (runWide bank 940 ⟨2167475892813905822794,2167477149335607863126,23531713488492,23531720618431,p0428,true⟩)
      2169786446641499207689 2169787703979948722459 23532882558023 23532889692058 = true := by decide +kernel

end Psi094.Range32.Chunks.C0428
