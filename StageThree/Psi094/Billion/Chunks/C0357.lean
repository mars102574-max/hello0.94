import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0357

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (849346560, 851443712]. -/
theorem ok :
    checkFast (trim 851443712 ps) 3240 8
      933872521191774448691 933873300796554128804 22605933670238 22605938608816 p0357
      936178159172146335224 936178940059617392880 22608645165247 22608650107921 = true := by decide +kernel

end Psi094.Billion.Chunks.C0357
