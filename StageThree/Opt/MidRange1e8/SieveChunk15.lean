import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk15
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 69173530047324598664
def psiHiIn  : Nat := 69173768908835065519
def lgLoIn   : Nat := 19744246874210
def lgHiIn   : Nat := 19744250260404
def psiLoOut : Nat := 73787134400942132646
def psiHiOut : Nat := 73787378094845788860
def lgLoOut  : Nat := 19815207720415
def lgHiOut  : Nat := 19815211122993

/-- Pure-kernel verification of segment range `[240, 256)` covering `(62914560, 67108864]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_15 240 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_15
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk15
