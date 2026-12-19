import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0437

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1017118720, 1019215872]. -/
theorem ok :
    checkFast (trim 1019215872 ps) 3880 8
      1118339996949361401770 1118340879377775070614 22804133478252 22804138744510 p0437
      1120645529222207490127 1120646412628306276482 22806398176265 22806403446619 = true := by decide +kernel

end Psi094.Billion.Chunks.C0437
