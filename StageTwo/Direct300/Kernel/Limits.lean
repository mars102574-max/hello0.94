import Direct300.Kernel.Find
import Direct300.Certification

namespace Direct300.Kernel
open Buthe.StageTwo Buthe.StageTwo.Opt Buthe.Opt.Stage2TopWindowGlue
open Psi094.Shard
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Both Turing integrals use steps no longer than 1/32 between gains. -/
def fill (x y : ℕ) : List TuringStep :=
  let d := unit/32
  (List.range ((y-x+(d-1))/d)).map fun j => ⟨min (x+(j+1)*d) y, []⟩

def steps (y : ℕ) : ℕ → Psi094.Shard.Data → List TuringStep
  | x, [] => fill x y
  | x, (l,r)::rest => fill x l ++ (⟨r,[(l,r)]⟩ :: steps y r rest)

-- Approximate (midpoint/2)^2 by a power of two. The anchor is proved for any exponent.
def exponent (a b : ℕ) : ℕ :=
  let u := (a+b)^2 / 16
  let k := u.log2
  if 3*u ≤ 4*2^k then k else k+1

def before (a b n : ℕ) (xs : Psi094.Shard.Data) : Bool :=
  let ts := steps (b*unit) (a*unit) xs
  checkStepsGainsSubseq ts xs &&
  checkTuringLowerGains (Psi094.Tail.anchor (exponent a b) 0) unit (a*unit) (b*unit) n ts

def after (a b n : ℕ) (xs : Psi094.Shard.Data) : Bool :=
  let ts := steps (b*unit) (a*unit+1) xs
  checkStepsGainsSubseq ts xs &&
  checkTuringUpperGains (Psi094.Tail.anchor (exponent a b) 0) unit (a*unit+1) n ts

structure Pack (a b : ℕ) where
  rows : Psi094.Shard.Data
  count : ℕ
  width : ℕ
  sheet : Sheet a b count width rows

variable {a b c d n : ℕ}

def Pack.join (x : Pack a b) (y : Pack b c) : Pack a c :=
  ⟨x.rows ++ y.rows, x.count + y.count, x.width + y.width, x.sheet.append y.sheet⟩

def pack (a b : ℕ) (ps : List Bracket) (ok : validRows a b ps = true) : Pack a b :=
  ⟨data ps, (data ps).length, span (data ps), rows_sound ok⟩

theorem Pack.lower (p : Pack a b) (ok : before a b n p.rows = true) :
    n ≤ ZetaWindow.count 0 (b:ℝ) := by
  simp only [before,Bool.and_eq_true] at ok
  exact DirectCertificate.lower p.sheet ok.1 ok.2

theorem Pack.upper (p : Pack a b) (ok : after a b n p.rows = true) :
    ZetaWindow.count 0 (a:ℝ) ≤ n := by
  simp only [after,Bool.and_eq_true] at ok
  exact DirectCertificate.upper p.sheet ok.1 ok.2

theorem certify {s : Slice} {ok : s.Valid}
    (p : Pack s.lower s.upper) (l : Pack a s.lower) (r : Pack s.upper d)
    (hc : p.count = s.expected)
    (hl : before a s.lower s.prefixLo l.rows = true)
    (hr : after s.upper d s.prefixHi r.rows = true) :
    Certified (.leaf s ok) p.rows :=
  Certified.leaf (w:=p.width) (hc ▸ p.sheet) (l.lower hl) (r.upper hr)

end Direct300.Kernel
