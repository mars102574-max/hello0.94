import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0506
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2134900736,2136997888]. -/
theorem ok :
    finalOK (runWide bank 1018 ⟨2347338225703778828269,2347339547311017539876,23619361255829,23619368705256,p0506,true⟩)
      2349641319609840032558 2349642642054241787030 23620440794013 23620448247536 = true := by decide +kernel

end Psi094.Range32.Chunks.C0506
