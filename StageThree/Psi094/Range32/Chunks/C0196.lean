import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0196
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1484783616,1486880768]. -/
theorem ok :
    finalOK (runWide bank 708 ⟨1632529987684019880802,1632531060983299802469,23220072974265,23220079153931,p0196,true⟩)
      1634840833615590772179 1634841907681393274098 23221624858566 23221631042328 = true := by decide +kernel

end Psi094.Range32.Chunks.C0196
