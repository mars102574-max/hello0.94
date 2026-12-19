import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0427
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1969225728,1971322880]. -/
theorem ok :
    finalOK (runWide bank 939 ⟨2165169783446029034986,2165171039144162760190,23530543174608,23530550300451,p0427,true⟩)
      2167475892813905822794 2167477149335607863126 23531713488492 23531720618431 = true := by decide +kernel

end Psi094.Range32.Chunks.C0427
