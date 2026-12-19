import Psi094.Q40.Kernel

namespace Generated.Psi094.Stage2.H375Q
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def sampleIdxs : List Nat := [

]

def sampleIdxsOdd : List Nat := [

]

def cert : OSWindowCert where
  t0Num := 39321599932891136
  hNum := 49152
  tShift := 20
  M := 2048
  K := 2048
  cIdx := 1024
  ν := 77254
  sieveDepth := 9
  R := 8
  duNum := 378405533
  duShift := 36
  maxGap80 := 3331740747163919974398
  taylorRad80 := 1152921504606846976
  anchor := {
    u0 := F80.ofNat 354577405862133891072
    invU0 := ⟨3409, 2⟩
    logU0 := ⟨57203297115739249860696814, 2⟩
  }
  sampleIdxs := sampleIdxs
  initNeg := true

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

end Generated.Psi094.Stage2.H375Q
