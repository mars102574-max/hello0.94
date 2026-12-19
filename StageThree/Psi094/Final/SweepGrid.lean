import Psi094.Final.Stream

namespace Psi094.Final.Eval
open Buthe
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure Job where
  band : Band
  lattice : Lattice
  sums : Source

def job (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) : Job :=
  ⟨w, q, source w.H pre tree⟩

def Job.test (j : Job) (i : ℕ) : Bool := j.sums.cell j.band j.lattice i

def Job.read (j : Job) (n : ℕ) : Reading :=
  j.sums.read (siteQ j.lattice.origin step n)

def Job.seed (j : Job) (i : ℕ) : List Reading :=
  (List.range 31).map (fun k => j.read (i+k))

def Job.advance (j : Job) (i : ℕ) (prev : List Reading) : Option (List Reading) :=
  let window := prev ++ [j.read (i+31)]
  let a := j.lattice.origin + i*step
  if checkWindow j.band.H (j.sums.room j.band) a window then some window.tail else none

theorem Job.advance_eq (j : Job) (i : ℕ) :
    j.advance i (j.seed i) = if j.test i then some (j.seed (i+1)) else none := by
  let nodes := (List.range 32).map (fun k => j.read (i+k))
  have fill : j.seed i ++ [j.read (i+31)] = nodes := by
    dsimp only [Job.seed,nodes]
    rw [show List.range 32 = List.range 31 ++ [31] from List.range_succ,List.map_append]
    rfl
  have shift : nodes.tail = j.seed (i+1) := by
    dsimp only [nodes,Job.seed]
    rw [show List.range 32 = 0 :: (List.range 31).map Nat.succ from List.range_succ_eq_map]
    simp only [List.map_cons,List.tail_cons,List.map_map,Function.comp_def]
    have e (k : ℕ) : i+k.succ = i+1+k := by omega
    apply List.map_congr_left
    intro k _
    rw [e]
  have atSite (k : ℕ) : j.read (i+k) =
      j.sums.read (siteQ (j.lattice.origin+i*step) step k) := by
    unfold Job.read
    congr 1
    unfold siteQ
    push_cast
    ring
  have eq : checkWindow j.band.H (j.sums.room j.band)
      (j.lattice.origin + i*step) nodes = j.test i := by
    simp only [Job.test, Source.cell, nodes, atSite]
  simp only [Job.advance,fill,eq,shift]

def Job.walk (j : Job) : ℕ → ℕ → ℕ → List Reading → Option (List Reading)
  | 0, _, _, _ => none
  | k+1, l, u, prev =>
    if l+1 = u then j.advance l prev
    else if l+1 < u then
      let m := (l+u)/2
      (j.walk k l m prev).bind (j.walk k m u)
    else none

def Job.scan (j : Job) (k a b : ℕ) : Bool :=
  (j.walk k a b (j.seed a)).isSome

def Job.reference (j : Job) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, l, u =>
    if l+1 = u then j.test l
    else if l+1 < u then
      let m := (l+u)/2
      j.reference k l m && j.reference k m u
    else false

theorem Job.walk_eq (j : Job) (k a b : ℕ) :
    j.walk k a b (j.seed a) =
    if j.reference k a b then some (j.seed b) else none := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    rw [Job.walk,Job.reference]
    by_cases h : a+1 = b
    · subst b
      simp only [ite_true, Job.advance_eq]
    · simp only [ite_eq_right h]
      by_cases h' : a+1 < b
      · simp only [ite_eq_left h',ih]
        cases he : j.reference k a ((a+b)/2) <;> simp [ih]
      · simp [h']

theorem Job.scan_eq (j : Job) (k a b : ℕ) :
    j.scan k a b = j.reference k a b := by
  rw [Job.scan,Job.walk_eq]
  cases j.reference k a b <;> rfl

def Job.check (j : Job) (l u : ℕ) : Bool :=
  j.scan ((u-l).log2 + 2) l u

def Job.Span (j : Job) (l u : ℕ) : Prop :=
  ∀ i : ℕ, l ≤ i → i < u → j.test i = true

def Job.Passed (j : Job) : Prop := j.Span 0 j.lattice.cells

variable {j : Job} {a b c k : ℕ}

theorem Job.Span.join (l : j.Span a b) (r : j.Span b c) : j.Span a c := by
  intro i hl hu
  exact (lt_or_ge i b).elim (l i hl) (fun h => r i h hu)

theorem Job.scan_sound (ok : j.scan k a b = true) : j.Span a b := by
  rw [Job.scan_eq] at ok
  induction k generalizing a b with
  | zero => simp [Job.reference] at ok
  | succ k ih =>
    rw [Job.reference] at ok
    split at ok
    · intro i hl hu
      have he : i = a := by omega
      exact he.symm ▸ ok
    · split at ok
      · simp only [Bool.and_eq_true] at ok
        exact (ih ok.1).join (ih ok.2)
      · contradiction

theorem Job.checked (ok : j.check a b = true) : j.Span a b := Job.scan_sound ok

theorem Job.passed (h : j.Span 0 j.lattice.cells) : j.Passed := h

theorem guard_of_test (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) (hH : 0 < w.H) {i : ℕ}
    (ht : (job w q pre tree).test i = true) :
    Guarded w.H (table pre rs) (w.room (table pre rs))
      ((q.origin:ℝ)+i*(step:ℝ)) step := by
  change (source w.H pre tree).cell w q i = true at ht
  rw [source_eq,cell_eq] at ht
  let a := q.origin + i * step
  have h : (propose w.H (table pre rs) a).check w.H (table pre rs)
      (w.room (table pre rs)) a step = true := ht
  have g := Piece.sound hH (by norm_num [step]) h 0 (by change 0 < 1;decide)
  rw [Nat.cast_zero,zero_mul,add_zero] at g
  dsimp only [a] at g
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at g
  exact g

theorem cells_of_job (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs)
    (h : (job w q pre tree).Passed) : w.Cells q (table pre rs) := by
  intro hH i hi
  exact guard_of_test w q pre tree hH (h i (Nat.zero_le _) hi)

end Psi094.Final.Eval
