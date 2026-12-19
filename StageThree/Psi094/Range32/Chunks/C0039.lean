import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0039
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1155530752,1157627904]. -/
theorem ok :
    finalOK (runWide bank 551 ⟨1270516948700128331482,1270517903184477288986,22944415547425,22944421084019,p0039,true⟩)
      1272825830748746086860 1272826785986326255457 22946409220907 22946414761597 = true := by decide +kernel

end Psi094.Range32.Chunks.C0039
