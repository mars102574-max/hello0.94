import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0162

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (440401920, 442499072]. -/
theorem ok :
    checkFast (trim 442499072 ps) 1680 8
      484223410164489889408 484223997789179938980 21883797332592 21883801472450 p0162
      486534019980441966251 486534608608562933108 21889020673858 21889024817812 = true := by decide +kernel

end Psi094.Billion.Chunks.C0162
