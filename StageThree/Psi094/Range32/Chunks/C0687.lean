import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0687
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2514485248,2516582400]. -/
theorem ok :
    finalOK (runWide bank 1199 ⟨2764697766550306031070,2764699248158607730283,23799293705054,23799301895857,p0687,true⟩)
      2767004307514531877868 2767005790068916771284 23800210344546 23800218539445 = true := by decide +kernel

end Psi094.Range32.Chunks.C0687
