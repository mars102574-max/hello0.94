import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0363

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (861929472, 864026624]. -/
theorem ok :
    checkFast (trim 864026624 ps) 3288 8
      947698151587837238964 947698938124618439302 22622103235865 22622108199019 p0363
      950005583721499167952 950006371466154010380 22624775194925 22624780162175 = true := by decide +kernel

end Psi094.Billion.Chunks.C0363
