import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0049

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (203423744, 205520896]. -/
theorem ok :
    checkSieveChunk1e8 (trim 205520896 ps) 776 8
      223664999025336920373 223665412710468351022 21034538573726 21034542250736 p0049
      225971003076677928221 225971418884407401856 21045815712882 21045819393988 = true := by decide +kernel

end Psi094.Billion.Chunks.C0049
