import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0187

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (492830720, 494927872]. -/
theorem ok :
    checkFast (trim 494927872 ps) 1880 8
      541879055557965194122 541879667334359832682 22007468132800 22007472375058 p0187
      544184466825198245931 544185079528381734450 22012136976909 22012141223263 = true := by decide +kernel

end Psi094.Billion.Chunks.C0187
