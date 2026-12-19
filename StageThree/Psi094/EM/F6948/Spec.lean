import Psi094.Q40.Kernel

namespace Generated.Psi094.EM.F6948
open _root_.Psi094.Q40 Buthe.StageTwo.Opt.OSKernel
set_option maxRecDepth 262144
set_option maxHeartbeats 0

def sampleIdxs : List Nat := [

]

def sampleIdxsOdd : List Nat := [

]

def cert : OSWindowCert where
  t0Num := 7284457472
  hNum := 49152
  tShift := 20
  M := 2048
  K := 2048
  cIdx := 1024
  ν := 2047
  sieveDepth := 9
  R := 8
  duNum := 256335019
  duShift := 36
  maxGap80 := 2256948573020304179198
  taylorRad80 := 1152921504606846976
  anchor := {
    u0 := F80.ofNat 11943936
    invU0 := ⟨101216702736403575, 2⟩
    logU0 := ⟨19700333896308805931426573, 2⟩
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

end Generated.Psi094.EM.F6948
