import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0507
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2136997888,2139095040]. -/
theorem ok :
    finalOK (runWide bank 1019 ⟨2349641319609840032558,2349642642054241787030,23620440794013,23620448247536,p0507,true⟩)
      2351941058163293125996 2351942381451775277055 23621519273303 23621526730922 = true := by decide +kernel

end Psi094.Range32.Chunks.C0507
