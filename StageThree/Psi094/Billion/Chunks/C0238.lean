import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0238

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (599785472, 601882624]. -/
theorem ok :
    checkFast (trim 601882624 ps) 2288 8
      659472561249606385597 659473220692593392335 22223419035730 22223423486884 p0238
      661782340416689811987 661783000795401530535 22227256774380 22227261229630 = true := by decide +kernel

end Psi094.Billion.Chunks.C0238
