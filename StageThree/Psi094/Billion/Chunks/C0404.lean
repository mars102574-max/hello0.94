import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0404

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (947912704, 950009856]. -/
theorem ok :
    checkFast (trim 950009856 ps) 3616 8
      1042234834593338692071 1042235670971412340844 22726654581284 22726659712374 p0404
      1044539095489878878949 1044539933321385201173 22729084440241 22729089575427 = true := by decide +kernel

end Psi094.Billion.Chunks.C0404
