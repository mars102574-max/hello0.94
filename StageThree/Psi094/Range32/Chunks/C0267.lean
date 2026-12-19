import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0267
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1633681408,1635778560]. -/
theorem ok :
    finalOK (runWide bank 779 ⟨1796261370814298069832,1796262498913441261981,23325149820250,23325156290733,p0267,true⟩)
      1798568694321346090305 1798569823200255950759 23326560353246 23326566827825 = true := by decide +kernel

end Psi094.Range32.Chunks.C0267
