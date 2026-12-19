import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk09
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 41503092259119438415
def psiHiIn  : Nat := 41503293890245768346
def lgLoIn   : Nat := 19182588210276
def lgHiIn   : Nat := 19182591498166
def psiLoOut : Nat := 46116538605322672812
def psiHiOut : Nat := 46116747808035100515
def lgLoOut  : Nat := 19298433314135
def lgHiOut  : Nat := 19298436618409

/-- Pure-kernel verification of segment range `[144, 160)` covering `(37748736, 41943040]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_09 144 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_09
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk09
