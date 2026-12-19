import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0376
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1862270976,1864368128]. -/
theorem ok :
    finalOK (runWide bank 888 ⟨2047584537289213935614,2047585751588846424413,23469142435028,23469149351975,p0376,true⟩)
      2049895088255564828514 2049896303360901962907 23470379925261 23470386846304 = true := by decide +kernel

end Psi094.Range32.Chunks.C0376
