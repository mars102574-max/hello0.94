import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0357
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1822425088,1824522240]. -/
theorem ok :
    finalOK (runWide bank 869 ⟨2003781467671921189600,2003782666731467566533,23445361553781,23445368392904,p0357,true⟩)
      2006088600437801757753 2006089800301322748099 23446626085285 23446632928504 = true := by decide +kernel

end Psi094.Range32.Chunks.C0357
