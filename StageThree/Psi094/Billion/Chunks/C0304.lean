import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0304

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (738197504, 740294656]. -/
theorem ok :
    checkFast (trim 740294656 ps) 2816 8
      811653507277740682173 811654229920944317625 22451720795911 22451725517401 p0304
      813962411743252251238 813963135341389923198 22454839977591 22454844703177 = true := by decide +kernel

end Psi094.Billion.Chunks.C0304
