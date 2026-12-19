import Opt.MidRange1e8.SieveInit

namespace Buthe.Opt.MidRange1e8.SieveChunk10
open Buthe.Opt.MidRange1e8.SieveKernel Buthe.Opt.MidRange1e8.SieveInit
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def psiLoIn  : Nat := 46116538605322672812
def psiHiIn  : Nat := 46116747808035100515
def lgLoIn   : Nat := 19298433314135
def lgHiIn   : Nat := 19298436618409
def psiLoOut : Nat := 50730386433067837937
def psiHiOut : Nat := 50730602525210817391
def lgLoOut  : Nat := 19403227956851
def lgHiOut  : Nat := 19403231277509

/-- Pure-kernel verification of segment range `[160, 176)` covering `(41943040, 46137344]`. -/
theorem chunk_ok :
    checkSieveChunk1e8 ops_10 160 16
      psiLoIn psiHiIn lgLoIn lgHiIn pp_10
      psiLoOut psiHiOut lgLoOut lgHiOut = true := by
  decide +kernel

end Buthe.Opt.MidRange1e8.SieveChunk10
