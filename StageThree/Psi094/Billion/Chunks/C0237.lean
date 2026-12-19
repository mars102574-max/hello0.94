import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0237

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (597688320, 599785472]. -/
theorem ok :
    checkFast (trim 599785472 ps) 2280 8
      657171492441493455171 657172150985303565926 22219567854832 22219572301890 p0237
      659472561249606385597 659473220692593392335 22223419035730 22223423486884 = true := by decide +kernel

end Psi094.Billion.Chunks.C0237
