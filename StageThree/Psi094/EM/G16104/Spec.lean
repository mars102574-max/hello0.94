import Psi094.Q40.Kernel

namespace Generated.Psi094.EM.G16104
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def sampleIdxs : List Nat := [

]

def sampleIdxsOdd : List Nat := [

]

def cert : OSWindowCert where
  t0Num := 16885219328
  hNum := 49152
  tShift := 20
  M := 2048
  K := 2048
  cIdx := 1024
  ν := 4095
  sieveDepth := 9
  R := 8
  duNum := 279647906
  duShift := 36
  maxGap80 := 2462211151863008460798
  taylorRad80 := 1152921504606846976
  anchor := {
    u0 := F80.ofNat 63700992
    invU0 := ⟨18978131763075670, 2⟩
    logU0 := ⟨21724047228280012804548226, 2⟩
  }
  sampleIdxs := sampleIdxs
  initNeg := false

def certOdd : OSWindowCert := { cert with sampleIdxs := sampleIdxsOdd, initNeg := !cert.initNeg }

def tcNum : Nat := Nat.add cert.t0Num (Nat.mul cert.cIdx cert.hNum)
def h96 : Nat := Nat.shiftLeft cert.hNum (Nat.sub 96 cert.tShift)
def du96 : Nat := Nat.shiftLeft cert.duNum (Nat.sub 96 cert.duShift)
def halfDu96 : Nat := Nat.shiftRight du96 1
def alpha96 : Nat := Nat.shiftRight (Nat.mul du96 h96) 96
def beta96 : Nat := Nat.shiftRight alpha96 1
def step2Neg : CN48 := cosSinNeg48 alpha96
def maxGap96 : Nat := Nat.shiftLeft cert.maxGap80 16
def invHalfDu48 : Nat := Nat.div (Nat.shiftLeft 1 144) halfDu96

end Generated.Psi094.EM.G16104
