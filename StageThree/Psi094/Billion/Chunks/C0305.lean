import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0305

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (740294656, 742391808]. -/
theorem ok :
    checkFast (trim 742391808 ps) 2824 8
      813962411743252251238 813963135341389923198 22454839977591 22454844703177 p0305
      816274600656191952895 816275325212225495612 22457950335517 22457955065199 = true := by decide +kernel

end Psi094.Billion.Chunks.C0305
