import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0390

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (918552576, 920649728]. -/
theorem ok :
    checkFast (trim 920649728 ps) 3504 8
      1009957500673780336149 1009958319570120582351 22692060377206 22692065450952 p0390
      1012268542077571210769 1012269362316372084517 22694567814626 22694572892468 = true := by decide +kernel

end Psi094.Billion.Chunks.C0390
