import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0114

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (339738624, 341835776]. -/
theorem ok :
    checkFast (trim 341835776 ps) 1296 8
      373541274155984180940 373541811350823534436 21598461853803 21598465797053 p0114
      375851558993260396720 375852097317175368162 21605228098877 21605232046223 = true := by decide +kernel

end Psi094.Billion.Chunks.C0114
