import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0236

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (595591168, 597688320]. -/
theorem ok :
    checkFast (trim 597688320 ps) 2272 8
      654861947652988124088 654862605246807955851 22215703137160 22215707580122 p0236
      657171492441493455171 657172150985303565926 22219567854832 22219572301890 = true := by decide +kernel

end Psi094.Billion.Chunks.C0236
