import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0377
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1864368128,1866465280]. -/
theorem ok :
    finalOK (runWide bank 889 ⟨2049895088255564828514,2049896303360901962907,23470379925261,23470386846304,p0377,true⟩)
      2052193446593084255644 2052194662500644442177 23471616024272 23471622949411 = true := by decide +kernel

end Psi094.Range32.Chunks.C0377
