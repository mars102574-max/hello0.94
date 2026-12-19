import Psi094.Billion.Data
import Psi094.Billion.Narrow

namespace Psi094.Billion.Chunks.C0004

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (109051904, 111149056]. -/
theorem ok :
    checkShort (trim 111149056 ps) 416 8
      119908306362441481895 119908618024819131089 20349029168177 20349032652675 p0004
      122214222172735231994 122214535565349097896 20369972875939 20369976368629 = true := by decide +kernel

end Psi094.Billion.Chunks.C0004
