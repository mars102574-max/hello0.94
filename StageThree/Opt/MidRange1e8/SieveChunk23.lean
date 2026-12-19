import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk23
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 106067450459987960528
def psiHiIn  : Nat := 106067744574472719097
def lgLoIn   : Nat := 20214226501751
def lgHiIn   : Nat := 20214229961673
def psiLoOut : Nat := 110677382439060275836
def psiHiOut : Nat := 110677682547234903985
def lgLoOut  : Nat := 20261021288583
def lgHiOut  : Nat := 20261024756697

/-- Pure-kernel verification of segment range `[368, 384)` covering `(96468992, 100663296]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_23 368 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_23
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk23
