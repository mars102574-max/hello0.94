import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0498
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2118123520,2120220672]. -/
theorem ok :
    finalOK (runWide bank 1010 ⟨2328914111300152930109,2328915426145790631134,23610686579181,23610693995840,p0498,true⟩)
      2331219334741867931280 2331220650422919718114 23611774663954 23611782084709 = true := by decide +kernel

end Psi094.Range32.Chunks.C0498
