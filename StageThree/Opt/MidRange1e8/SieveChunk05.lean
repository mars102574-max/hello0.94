import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk05
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 23057559376978198374
def psiHiIn  : Nat := 23057719247867288639
def lgLoIn   : Nat := 18536309970585
def lgHiIn   : Nat := 18536313192938
def psiLoOut : Nat := 27670039002556459245
def psiHiOut : Nat := 27670211784740929255
def lgLoOut  : Nat := 18736774633966
def lgHiOut  : Nat := 18736777872704

/-- Pure-kernel verification of segment range `[80, 96)` covering `(20971520, 25165824]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_05 80 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_05
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk05
