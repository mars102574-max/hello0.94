import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0252

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (629145600, 631242752]. -/
theorem ok :
    checkFast (trim 631242752 ps) 2400 8
      691759018219460749769 691759690510829579559 22275965396570 22275969905068 p0252
      694062360121567531143 694063033415786161045 22279624338736 22279628851330 = true := by decide +kernel

end Psi094.Billion.Chunks.C0252
