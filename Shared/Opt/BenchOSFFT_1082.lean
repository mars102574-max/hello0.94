import Opt.OSFFTKernel

/-! Pure-`Init` OS-FFT MegaLeaf Benchmark: BenchOSFFT_1082
    t0 = 1082.0000, tEnd = 1145.8750, M = 512, K = 256, nu = 13, R = 7
    Certified alternating-sign samples = 54 -> **53 distinct critical-line zeros**! -/

namespace Buthe.StageTwo.Opt.BenchOSFFT_1082

open Buthe.StageTwo.Opt.OSKernel

set_option maxRecDepth 262144
set_option maxHeartbeats 0

def sampleIdxs : List Nat := [
  0, 9, 15, 24, 35, 46, 58, 66, 75, 85, 95, 103, 112, 124, 137, 144, 153, 162, 170, 182,
  193, 202, 212, 222, 231, 240, 248, 259, 271, 282, 290, 297, 307, 318, 326, 337, 348, 358, 368, 376,
  385, 392, 405, 418, 426, 434, 444, 453, 463, 472, 481, 494, 505, 511
]

def cert : OSWindowCert where
  t0Num := 1134559232
  hNum := 131072
  tShift := 20
  M := 512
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
    u0 := F80.ofNat 314928 -- 2^4 * 3^9
    invU0 := ⟨3838737170447305971, 2⟩
    logU0 := ⟨15305120947139187794701429, 2⟩
  }
  sampleIdxs := sampleIdxs
  initNeg := false

theorem ok : checkOSWindow cert = true := by decide +kernel

#print axioms ok

end Buthe.StageTwo.Opt.BenchOSFFT_1082
