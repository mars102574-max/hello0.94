import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0243
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1583349760,1585446912]. -/
theorem ok :
    finalOK (runWide bank 755 ⟨1740921029089468499252,1740922138581735242970,23290742516241,23290748888420,p0243,true⟩)
      1743224427190731471599 1743225537454504970972 23292197857823 23292204234098 = true := by decide +kernel

end Psi094.Range32.Chunks.C0243
