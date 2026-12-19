import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0021

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (144703488, 146800640]. -/
theorem ok :
    checkSieveChunk1e8 (trim 146800640 ps) 552 8
      159106499644101334820 159106852319176528976 20660040051514 20660043613836 p0021
      161410968270496424043 161411323218428406908 20675860633592 20675864200010 = true := by decide +kernel

end Psi094.Billion.Chunks.C0021
