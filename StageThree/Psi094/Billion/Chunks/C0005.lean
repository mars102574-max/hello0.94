import Psi094.Billion.Data
import Psi094.Billion.Narrow

namespace Psi094.Billion.Chunks.C0005

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (111149056, 113246208]. -/
theorem ok :
    checkShort (trim 113246208 ps) 424 8
      122214222172735231994 122214535565349097896 20369972875939 20369976368629 p0005
      124520460136619678307 124520775118985595391 20390525089345 20390528590227 = true := by decide +kernel

end Psi094.Billion.Chunks.C0005
