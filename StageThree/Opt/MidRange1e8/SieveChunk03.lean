import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk03
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 13835557998416139558
def psiHiIn  : Nat := 13835691436561255429
def lgLoIn   : Nat := 17974651282405
def lgHiIn   : Nat := 17974654455606
def psiLoOut : Nat := 18445948261484376325
def psiHiOut : Nat := 18446092326505798409
def lgLoOut  : Nat := 18290961049667
def lgHiOut  : Nat := 18290964255636

/-- Pure-kernel verification of segment range `[48, 64)` covering `(12582912, 16777216]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_03 48 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_03
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk03
