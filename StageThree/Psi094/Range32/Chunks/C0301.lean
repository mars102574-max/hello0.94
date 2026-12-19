import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0301
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1704984576,1707081728]. -/
theorem ok :
    finalOK (runWide bank 813 ⟨1874648916921562155809,1874650071596797516530,23372120968735,23372127578482,p0301,true⟩)
      1876959002248935553978 1876960157709371080463 23373472548747 23373479162590 = true := by decide +kernel

end Psi094.Range32.Chunks.C0301
