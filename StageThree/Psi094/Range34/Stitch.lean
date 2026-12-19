import Psi094.Range32.Result

/-! Small pure Nat identities for memory-bounded replay. Each checkpoint
is reified as an untrusted literal and checked against the preceding
checkpoint before the resulting bitmap can be used by the walk. -/
namespace Psi094.Range34
open Psi094.Range32
open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 300000

abbrev Patterns := List (Nat × Nat)

def raw (s : Nat) : Patterns → Nat → Nat
  | [], a => a
  | (d,v)::ds, a => raw s ds (Nat.lor a (place s d v))

def crop (a : Nat) := Nat.land a (Nat.sub (Nat.shiftLeft 1 bits) 1)

def Link (s : Nat) (ds : Patterns) (a b : Nat) : Prop := raw s ds a = b

theorem raw_append (s : Nat) (ds es : Patterns) (a : Nat) :
    raw s (ds ++ es) a = raw s es (raw s ds a) := by
  induction ds generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨d,v⟩
    rw [List.cons_append,raw,raw,ih]

theorem Link.chain {s a b c : Nat} {ds es : Patterns}
    (h : Link s ds a b) (k : Link s es b c) : Link s (ds++es) a c := by
  unfold Link at *
  rw [raw_append,h,k]

theorem combine_raw (s : Nat) (ds : Patterns) (a : Nat) :
    combine s ds a = crop (raw s ds a) := by
  induction ds generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨d,v⟩
    rw [combine,raw,ih]

def walk (i z : Nat) (st : WalkState) :=
  wideTree INIT_LIM_1E8 CHECK_FROM_1E8 10 10 (Nat.mul i width) (crop z) st

theorem finish {i z ql qh ml mh : Nat} {ds : Patterns} {st : WalkState}
    (h : Link (Nat.mul i width) ds 0 z) (k : finalOK (walk i z st) ql qh ml mh = true) :
    finalOK (runWide ds i st) ql qh ml mh = true := by
  unfold runWide
  unfold Link at h
  simp only [combine_raw,h]
  exact k

def proposals (s : Nat) : List Patterns → Nat → List Nat
  | [], _ => []
  | ds::rest, a =>
    let b := raw s ds a
    b :: proposals s rest b

def select (xs : List Nat) (i : Nat) := xs[i]?.getD 0

#print axioms finish
end Psi094.Range34
