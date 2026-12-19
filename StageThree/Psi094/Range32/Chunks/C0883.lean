import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0883
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2925527040,2927624192]. -/
theorem ok :
    finalOK (runWide bank 1395 ⟨3216657421823099260969,3216659094194536659013,23965766516607,23965775510226,p0883,true⟩)
      3218964763846753020915 3218966437256982201114 23966554412347 23966563410062 = true := by decide +kernel

end Psi094.Range32.Chunks.C0883
