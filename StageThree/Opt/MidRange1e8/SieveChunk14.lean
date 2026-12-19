import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk14
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 64563338813484888416
def psiHiIn  : Nat := 64563572552302918521
def lgLoIn   : Nat := 19668388417920
def lgHiIn   : Nat := 19668391787730
def psiLoOut : Nat := 69173530047324598664
def psiHiOut : Nat := 69173768908835065519
def lgLoOut  : Nat := 19744246874210
def lgHiOut  : Nat := 19744250260404

/-- Pure-kernel verification of segment range `[224, 240)` covering `(58720256, 62914560]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_14 224 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_14
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk14
