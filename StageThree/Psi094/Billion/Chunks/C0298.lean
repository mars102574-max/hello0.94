import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0298

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (725614592, 727711744]. -/
theorem ok :
    checkFast (trim 727711744 ps) 2768 8
      797828380389723748417 797829097154195084127 22432817565092 22432822262006 p0298
      800135175691145996143 800135893447760088008 22435990758849 22435995459859 = true := by decide +kernel

end Psi094.Billion.Chunks.C0298
