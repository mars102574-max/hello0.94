import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk02
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 9223066847469212002
def psiHiIn  : Nat := 9223185327247869898
def lgLoIn   : Nat := 17528837698106
def lgHiIn   : Nat := 17528840838538
def psiLoOut : Nat := 13835557998416139558
def psiHiOut : Nat := 13835691436561255429
def lgLoOut  : Nat := 17974651282405
def lgHiOut  : Nat := 17974654455606

/-- Pure-kernel verification of segment range `[32, 48)` covering `(8388608, 12582912]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_02 32 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_02
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk02
