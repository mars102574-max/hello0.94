import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0316
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1736441856,1738539008]. -/
theorem ok :
    finalOK (runWide bank 828 ⟨1909234827431406399895,1909235993916276689293,23392222263179,23392228934366,p0316,true⟩)
      1911543681852666676459 1911544849127098681797 23393549372762 23393556048045 = true := by decide +kernel

end Psi094.Range32.Chunks.C0316
