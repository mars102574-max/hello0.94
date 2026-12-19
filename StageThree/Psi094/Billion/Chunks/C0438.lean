import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0438

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1019215872, 1021313024]. -/
theorem ok :
    checkFast (trim 1021313024 ps) 3888 8
      1120645529222207490127 1120646412628306276482 22806398176265 22806403446619 p0438
      1122951541125265302677 1122952425511953556266 22808658219181 22808663493631 = true := by decide +kernel

end Psi094.Billion.Chunks.C0438
