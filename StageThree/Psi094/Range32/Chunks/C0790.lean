import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0790
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2730491904,2732589056]. -/
theorem ok :
    finalOK (runWide bank 1302 ⟨3002206808584081630251,3002208387926370205225,23889908262762,23889916875453,p0790,true⟩)
      3004518484657219802330 3004520064981721167123 23890752415359 23890761032146 = true := by decide +kernel

end Psi094.Range32.Chunks.C0790
