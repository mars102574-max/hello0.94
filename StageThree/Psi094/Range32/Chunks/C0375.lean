import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0375
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1860173824,1862270976]. -/
theorem ok :
    finalOK (runWide bank 887 ⟨2045280655985310944029,2045281869481830457083,23467903550436,23467910463287,p0375,true⟩)
      2047584537289213935614 2047585751588846424413 23469142435028 23469149351975 = true := by decide +kernel

end Psi094.Range32.Chunks.C0375
