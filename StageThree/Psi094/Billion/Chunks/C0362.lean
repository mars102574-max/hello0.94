import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0362

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (859832320, 861929472]. -/
theorem ok :
    checkFast (trim 861929472 ps) 3280 8
      945396873658714745565 945397658995228078794 22619424767738 22619429726796 p0362
      947698151587837238964 947698938124618439302 22622103235865 22622108199019 = true := by decide +kernel

end Psi094.Billion.Chunks.C0362
