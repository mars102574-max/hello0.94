import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0253

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (631242752, 633339904]. -/
theorem ok :
    checkFast (trim 633339904 ps) 2408 8
      694062360121567531143 694063033415786161045 22279624338736 22279628851330 p0253
      696365704439632778287 696366378658688721190 22283271145028 22283275661718 = true := by decide +kernel

end Psi094.Billion.Chunks.C0253
