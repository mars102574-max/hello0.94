import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0278
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1656750080,1658847232]. -/
theorem ok :
    finalOK (runWide bank 790 ⟨1821612742456154198853,1821613879120748225089,23340567043312,23340573558851,p0278,true⟩)
      1823921321651100926016 1823922459095608405961 23341957948347 23341964467982 = true := by decide +kernel

end Psi094.Range32.Chunks.C0278
