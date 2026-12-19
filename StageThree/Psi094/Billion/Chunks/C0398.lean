import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0398

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (935329792, 937426944]. -/
theorem ok :
    checkFast (trim 937426944 ps) 3568 8
      1028402424193517101736 1028403253120469497586 22711961568589 22711966675103 p0398
      1030706870399631236373 1030707700244368362336 22714424079737 22714429190347 = true := by decide +kernel

end Psi094.Billion.Chunks.C0398
