import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0171
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1432354816,1434451968]. -/
theorem ok :
    finalOK (runWide bank 683 ⟨1574886022702343724049,1574887076926900010356,23180546435196,23180552512462,p0171,true⟩)
      1577187212133665907287 1577188267118280703357 23182155082101 23182161163463 = true := by decide +kernel

end Psi094.Range32.Chunks.C0171
