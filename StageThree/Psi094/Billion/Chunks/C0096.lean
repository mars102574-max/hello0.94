import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0096

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (301989888, 304087040]. -/
theorem ok :
    checkFast (trim 304087040 ps) 1152 8
      332043187440011364012 332043703551736890197 21468958073760 21468961943282 p0096
      334342726792746413606 334343244114840486840 21476567178904 21476571052522 = true := by decide +kernel

end Psi094.Billion.Chunks.C0096
