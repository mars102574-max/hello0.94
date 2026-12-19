import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk04
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 18445948261484376325
def psiHiIn  : Nat := 18446092326505798409
def lgLoIn   : Nat := 18290961049667
def lgHiIn   : Nat := 18290964255636
def psiLoOut : Nat := 23057559376978198374
def psiHiOut : Nat := 23057719247867288639
def lgLoOut  : Nat := 18536309970585
def lgHiOut  : Nat := 18536313192938

/-- Pure-kernel verification of segment range `[64, 80)` covering `(16777216, 20971520]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_04 64 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_04
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk04
