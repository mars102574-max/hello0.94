import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0315
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1734344704,1736441856]. -/
theorem ok :
    finalOK (runWide bank 827 ⟨1906933425639433349312,1906934591334553799149,23390893549835,23390900216926,p0315,true⟩)
      1909234827431406399895 1909235993916276689293 23392222263179 23392228934366 = true := by decide +kernel

end Psi094.Range32.Chunks.C0315
