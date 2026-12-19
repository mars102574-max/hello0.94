import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0035

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (174063616, 176160768]. -/
theorem ok :
    checkSieveChunk1e8 (trim 176160768 ps) 664 8
      191389310699676252133 191389694238713179247 20863157317350 20863160937016 p0035
      193694573145183616688 193694958782128523971 20876325276637 20876328900399 = true := by decide +kernel

end Psi094.Billion.Chunks.C0035
