import Opt.OSFFTKernel

/-! Pure-`Init` OS-FFT MegaLeaf Benchmark: BenchOSFFT_1146
    t0 = 1146.0000, tEnd = 1210.0000, M = 513, K = 256, nu = 13, R = 7
    Certified alternating-sign samples = 55 -> **54 distinct critical-line zeros**! -/

namespace Buthe.StageTwo.Opt.BenchOSFFT_1146

open Buthe.StageTwo.Opt.OSKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

def sampleIdxs : List Nat := [
  0, 8, 17, 27, 38, 49, 59, 67, 77, 88, 94, 103, 115, 127, 136, 145, 152, 162, 172, 183,
  193, 202, 213, 222, 230, 239, 247, 260, 273, 280, 288, 297, 307, 316, 326, 337, 347, 357, 367, 374,
  381, 393, 404, 414, 424, 432, 441, 451, 460, 468, 480, 492, 502, 508, 512
]

def cert : OSWindowCert where
  t0Num := 1201668096
  hNum := 131072
  tShift := 20
  M := 513
  K := 256
  cIdx := 256
  ν := 13
  sieveDepth := 2
  R := 7
  duNum := 691223442
  duShift := 36
  maxGap80 := 6080065695570802507776
  taylorRad80 := 0
  anchor := {
    u0 := F80.ofNat 331776 -- 2^12 * 3^4
    invU0 := ⟨3643801298510528714, 2⟩
    logU0 := ⟨15368125326531207264470803, 2⟩
  }
  sampleIdxs := sampleIdxs
  initNeg := true

theorem ok : checkOSWindow cert = true := by decide +kernel

#print axioms ok

end Buthe.StageTwo.Opt.BenchOSFFT_1146
