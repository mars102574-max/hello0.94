import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0673
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2485125120,2487222272]. -/
theorem ok :
    finalOK (runWide bank 1185 ⟨2732427045369667439277,2732428514053692669106,23786379859960,23786387993419,p0673,true⟩)
      2734724830635061207124 2734726300233165963289 23787307324416 23787315461971 = true := by decide +kernel

end Psi094.Range32.Chunks.C0673
