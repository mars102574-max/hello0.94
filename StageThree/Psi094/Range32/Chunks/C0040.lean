import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0040
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1157627904,1159725056]. -/
theorem ok :
    finalOK (runWide bank 552 ⟨1272825830748746086860,1272826785986326255457,22946409220907,22946414761597,p0040,true⟩)
      1275126480048322814102 1275127436036437562187 22948399285920 22948404830706 = true := by decide +kernel

end Psi094.Range32.Chunks.C0040
