import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0644
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2424307712,2426404864]. -/
theorem ok :
    finalOK (runWide bank 1156 ⟨2665542990386781525393,2665544432592282583585,23759137318486,23759145333161,p0644,true⟩)
      2667854883779989334575 2667856326873488967977 23760088039801 23760096058572 = true := by decide +kernel

end Psi094.Range32.Chunks.C0644
