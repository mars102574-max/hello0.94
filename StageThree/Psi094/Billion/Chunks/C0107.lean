import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0107

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (325058560, 327155712]. -/
theorem ok :
    checkFast (trim 327155712 ps) 1240 8
      357403841722522169589 357404370904640429113 21549895100280 21549899014858 p0107
      359710220230148824112 359710750570445842000 21556965937107 21556969855781 = true := by decide +kernel

end Psi094.Billion.Chunks.C0107
