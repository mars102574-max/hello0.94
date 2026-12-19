import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0246

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (616562688, 618659840]. -/
theorem ok :
    checkFast (trim 618659840 ps) 2352 8
      677925371793985530994 677926038518849232444 22253752296194 22253756780116 p0246
      680226135753348914026 680226803397235637192 22257485783269 22257490271287 = true := by decide +kernel

end Psi094.Billion.Chunks.C0246
