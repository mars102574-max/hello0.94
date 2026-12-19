import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0816
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2785017856,2787115008]. -/
theorem ok :
    finalOK (runWide bank 1328 ⟨3062153154322168741390,3062154759195537533240,23911648305909,23911657025096,p0816,true⟩)
      3064462975776533301127 3064464581608672388286 23912475937584 23912484660867 = true := by decide +kernel

end Psi094.Range32.Chunks.C0816
