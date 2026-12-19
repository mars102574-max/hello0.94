import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0172
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1434451968,1436549120]. -/
theorem ok :
    finalOK (runWide bank 684 ⟨1577187212133665907287,1577188267118280703357,23182155082101,23182161163463,p0172,true⟩)
      1579495828949613563416 1579496884696719849739 23183761378891 23183767464349 = true := by decide +kernel

end Psi094.Range32.Chunks.C0172
