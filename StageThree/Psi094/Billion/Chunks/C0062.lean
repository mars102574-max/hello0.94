import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0062

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (230686720, 232783872]. -/
theorem ok :
    checkSieveChunk1e8 (trim 232783872 ps) 880 8
      253640544323407325017 253640989060522330735 21172823450868 21172827181126 p0062
      255945980251233106038 255946427345047043009 21182773848228 21182777582582 = true := by decide +kernel

end Psi094.Billion.Chunks.C0062
