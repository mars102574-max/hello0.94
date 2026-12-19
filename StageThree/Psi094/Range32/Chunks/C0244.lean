import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0244
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1585446912,1587544064]. -/
theorem ok :
    finalOK (runWide bank 756 ⟨1743224427190731471599,1743225537454504970972,23292197857823,23292204234098,p0244,true⟩)
      1745529320199519457442 1745530431237840489021 23293651275617 23293657655988 = true := by decide +kernel

end Psi094.Range32.Chunks.C0244
