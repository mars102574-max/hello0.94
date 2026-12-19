import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0661
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2459959296,2462056448]. -/
theorem ok :
    finalOK (runWide bank 1173 ⟨2704743804103772009975,2704745261711602089416,23775188831418,23775196915725,p0661,true⟩)
      2707047641431465187856 2707049099949855175304 23776125779990 23776133868393 = true := by decide +kernel

end Psi094.Range32.Chunks.C0661
