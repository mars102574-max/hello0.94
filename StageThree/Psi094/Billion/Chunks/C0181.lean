import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0181

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (480247808, 482344960]. -/
theorem ok :
    checkFast (trim 482344960 ps) 1832 8
      528047852832655742984 528048458887858875179 21979030912996 21979035130678 p0181
      530350539163493303167 530351146165400755164 21983821819336 21983826041114 = true := by decide +kernel

end Psi094.Billion.Chunks.C0181
