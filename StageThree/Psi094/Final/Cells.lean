import Psi094.Final.Cover
import Psi094.Final.Check

namespace Psi094.Final.Eval
open Buthe Psi094.Continuous
set_option autoImplicit false
set_option maxHeartbeats 1200000

def hull (lo hi : ℚ) : Ball := ⟨(lo+hi)/2, (hi-lo)/2⟩

/-- This is the smallest possible radius for an interval covering both endpoints. -/
theorem hull_minimal {lo hi c r : ℚ} (hl : c-r ≤ lo) (hu : hi ≤ c+r) :
    (hull lo hi).radius ≤ r := by
  unfold hull
  dsimp
  linarith

def enclose (f : ℕ → Ball) : Ball :=
  let first := f 0
  let bounds := (List.range 31).foldl (fun z j =>
    let b := f (j+1)
    (min z.1 (b.center-b.radius), max z.2 (b.center+b.radius)))
    (first.center-first.radius, first.center+first.radius)
  hull bounds.1 bounds.2

/-- Take the hull of all 32 sample intervals independently on each side.
The existing checker still requires every point to fit. -/
def proposal (read : ℚ → ℚ → Ball) (H : ℕ) (a : ℚ) : Piece :=
  let c := enclose (fun j => read piQ (siteQ a step j))
  let d := enclose (fun j => read (-piQ) (siteQ a step j))
  let cost := (exponential ((a+step)/2)).2 * (piQ/H)
  ⟨1, ⟨cost, c.center, c.radius, d.center, d.radius⟩⟩

def propose (H : ℕ) (xs : List ZeroBox) (a : ℚ) : Piece :=
  proposal (fun p t => sample H p t xs) H a

def cell (q : Lattice) (H : ℕ) (xs : List ZeroBox) (B : ℚ) (i : ℕ) : Bool :=
  let a := q.origin + i * step
  (propose H xs a).check H xs B a step

def Cells (q : Lattice) (H : ℕ) (xs : List ZeroBox) (B : ℚ) : Prop :=
  ∀ i : ℕ, i < q.cells → cell q H xs B i = true

/-- Partial runs can be combined using adjacent half-open index intervals. -/
def SpanOK (q : Lattice) (H : ℕ) (xs : List ZeroBox) (B : ℚ) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → cell q H xs B i = true

variable {q : Lattice} {H l u a b c : ℕ} {xs : List ZeroBox} {B : ℚ}

/-- Check n cells starting at index a. The empty interval is allowed. -/
def rangeCheck (q : Lattice) (H : ℕ) (xs : List ZeroBox) (B : ℚ) (a n : ℕ) : Bool :=
  (List.range n).all (fun j => cell q H xs B (a+j))

theorem of_rangeCheck {n : ℕ} (ok : rangeCheck q H xs B a n = true) :
    SpanOK q H xs B a (a+n) := by
  intro i hi hj
  have h := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hi] using h

theorem SpanOK.join (x : SpanOK q H xs B a b) (y : SpanOK q H xs B b c) :
    SpanOK q H xs B a c := by
  intro i lo hi
  exact (lt_or_ge i b).elim (x i lo) (fun h => y i h hi)

theorem SpanOK.finish (x : SpanOK q H xs B 0 q.cells) : Cells q H xs B :=
  fun i => x i (Nat.zero_le _)

theorem Cells.sound (hc : q.check l u = true) (hH : 0 < H)
    (ok : Cells q H xs B) : Mesh l u H xs B := by
  obtain ⟨hn,h₁,h₂⟩ := Lattice.sound hc
  have hp : 0 ≤ step := by norm_num [step]
  refine ⟨q.origin,step,q.cells,hn,hp,le_rfl,h₁,h₂,?_⟩
  intro i hi
  let x := q.origin + i*step
  have hv : (propose H xs x).check H xs B x step = true := ok i hi
  have g := Piece.sound hH hp hv
  have h := g 0 (by change 0 < 1; decide)
  rw [Nat.cast_zero,zero_mul,add_zero] at h
  dsimp only [x] at h
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at h
  exact h

end Psi094.Final.Eval
