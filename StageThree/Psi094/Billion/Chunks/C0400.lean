import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0400

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (939524096, 941621248]. -/
theorem ok :
    checkFast (trim 941621248 ps) 3584 8
      1033010100899109978513 1033010932135760045941 22716881088057 22716886202763 p0400
      1035316136402295811327 1035316968877965186827 22719332618079 22719337736881 = true := by decide +kernel

end Psi094.Billion.Chunks.C0400
