import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0451
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2019557376,2021654528]. -/
theorem ok :
    finalOK (runWide bank 963 ⟨2220537218831201416004,2220538494451778844961,23558292527743,23558299751890,p0451,true⟩)
      2222841864572621668837 2222843141019633302625 23559433689981 23559440918224 = true := by decide +kernel

end Psi094.Range32.Chunks.C0451
