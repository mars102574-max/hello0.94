import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0056

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (218103808, 220200960]. -/
theorem ok :
    checkSieveChunk1e8 (trim 220200960 ps) 832 8
      239804239823530475499 239804669978786780711 21111152442372 21111156148054 p0056
      242108314865168310824 242108747478693721668 21121674162991 21121677872769 = true := by decide +kernel

end Psi094.Billion.Chunks.C0056
