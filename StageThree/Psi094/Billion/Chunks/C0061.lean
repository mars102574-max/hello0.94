import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0061

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (228589568, 230686720]. -/
theorem ok :
    checkSieveChunk1e8 (trim 230686720 ps) 872 8
      251331570215138344440 251332012317955034011 21162782180989 21162785907151 p0061
      253640544323407325017 253640989060522330735 21172823450868 21172827181126 = true := by decide +kernel

end Psi094.Billion.Chunks.C0061
