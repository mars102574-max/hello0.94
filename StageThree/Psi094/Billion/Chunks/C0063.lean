import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0063

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (232783872, 234881024]. -/
theorem ok :
    checkSieveChunk1e8 (trim 234881024 ps) 888 8
      255945980251233106038 255946427345047043009 21182773848228 21182777582582 p0063
      258249010061298753077 258249460308952560300 21192635003056 21192638741506 = true := by decide +kernel

end Psi094.Billion.Chunks.C0063
