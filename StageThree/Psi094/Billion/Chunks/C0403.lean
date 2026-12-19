import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0403

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (945815552, 947912704]. -/
theorem ok :
    checkFast (trim 947912704 ps) 3608 8
      1039924498793027301999 1039925333754629333542 22724219340563 22724224467557 p0403
      1042234834593338692071 1042235670971412340844 22726654581284 22726659712374 = true := by decide +kernel

end Psi094.Billion.Chunks.C0403
