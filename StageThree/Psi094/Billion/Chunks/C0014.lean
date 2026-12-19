import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0014

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (130023424, 132120576]. -/
theorem ok :
    checkSieveChunk1e8 (trim 132120576 ps) 496 8
      142963543758459172154 142963879792426458835 20542422976543 20542426510193 p0014
      145268848665800651194 145269187410992555961 20560015535852 20560019073598 = true := by decide +kernel

end Psi094.Billion.Chunks.C0014
