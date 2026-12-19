import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0013

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (127926272, 130023424]. -/
theorem ok :
    checkSieveChunk1e8 (trim 130023424 ps) 488 8
      140655353009346403448 140655686605630818460 20524544346820 20524547876374 p0013
      142963543758459172154 142963879792426458835 20542422976543 20542426510193 = true := by decide +kernel

end Psi094.Billion.Chunks.C0013
