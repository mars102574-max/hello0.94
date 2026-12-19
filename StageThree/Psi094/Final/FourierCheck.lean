import Psi094.Final.FourierBatch

namespace Psi094.Final.Eval.Fourier
open Buthe
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem window_sound {H : ℕ} {B a : ℚ} {xs : List ZeroBox} {f : ℕ → Reading}
    (hH : 0 < H) (hf : ∀ j < 32, Encloses (f j) H xs (siteQ a step j))
    (ok : checkWindow H B a ((List.range 32).map f) = true) :
    Guarded H xs B a step := by
  let b := windowBox H a ((List.range 32).map f)
  simp only [checkWindow,Bool.and_eq_true,decide_eq_true_eq,List.all_map,
    List.all_eq_true,List.mem_range,Function.comp_apply,Reading.fits] at ok
  have hp : Continuous.Shared a step b.plus b.plusRadius 1 (Continuous.side H Weight.piC xs) := by
    intro j hj
    have h := (hf j hj).1.fits (ok.2 j hj).1.2
    rw [site_cast] at h
    exact h
  have hn : Continuous.Shared a step b.minus b.minusRadius 1 (Continuous.side H (-Weight.piC) xs) := by
    intro j hj
    have h := (hf j hj).2.fits (ok.2 j hj).2
    rw [site_cast] at h
    exact h
  have hc := burn_sound ok.1.2
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at hc
  have g := Block.sound ok.1.1.2 hH (by norm_num [step]) hc hp hn 0 (by decide)
  rwa [Nat.cast_zero,zero_mul,add_zero] at g

def cache (n : ℕ) (f : ℕ → Reading) : Tree.Memo Reading (n.log2+1) :=
  Tree.memo (n.log2+1) f

theorem cache_at {n i : ℕ} (f : ℕ → Reading) (hi : i < n) : (cache n f).get i = f i := by
  exact Tree.memo_eq _ (hi.trans Nat.lt_log2_self)

namespace Program

def cached (p : Program) (l u : ℕ) : Tree.Memo Reading ((u-l+31).log2+1) :=
  let count := u-l+31
  let v := p.run l count
  cache count v.read

def fast (p : Program) (l u : ℕ) : Bool :=
  let read := p.cached l u
  let w := p.direct.band
  let B := p.direct.sums.room w
  l < u && (List.range (u-l)).all fun i =>
    checkWindow w.H B (p.direct.lattice.origin + (l+i)*step)
      ((List.range 32).map fun j => read.get (i+j))

def check (p : Program) (l u : ℕ) : Bool :=
  p.fast l u || p.direct.check l u

def Span (p : Program) (l u : ℕ) : Prop :=
  ∀ i, l ≤ i → i < u → p.direct.test i = true ∨
    ∃ a b, a ≤ i ∧ i < b ∧ p.fast a b = true

def Passed (p : Program) := p.Span 0 p.direct.lattice.cells

variable {p : Program} {a b c : ℕ}

theorem Span.join (h : p.Span a b) (g : p.Span b c) : p.Span a c := by
  intro i lo hi
  exact (lt_or_ge i b).elim (h i lo) (fun hj => g i hj hi)

theorem fast_checked (h : p.fast a b = true) : p.Span a b :=
  fun _ lo hi => .inr ⟨a,b,lo,hi,h⟩

theorem checked (h : p.check a b = true) : p.Span a b := by
  rcases Bool.or_eq_true_iff.mp h with hf|hd
  · exact fast_checked hf
  · exact fun i lo hi => .inl (Job.checked hd i lo hi)

theorem passed (h : p.Span 0 p.direct.lattice.cells) : p.Passed := h

end Program

theorem fast_guard (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) (hH : 0 < w.H)
    {l u i : ℕ} (hl : l ≤ i) (hu : i < u) (ok : (program w q pre tree).fast l u = true) :
    Guarded w.H (table pre rs) (w.room (table pre rs))
      ((q.origin:ℝ)+i*(step:ℝ)) step := by
  let v := program w q pre tree
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (i-l)
    (List.mem_range.mpr (by omega))
  have hr : v.direct.sums.room v.direct.band = w.room (table pre rs) := by
    change (source w.H pre tree).room w = _
    rw [source_eq]
    rfl
  change checkWindow w.H (v.direct.sums.room v.direct.band)
      (q.origin + (↑l + ↑(i-l):ℚ)*step)
      ((List.range 32).map fun j => (v.cached l u).get (i-l+j)) = true at h
  rw [hr,← Nat.cast_add,Nat.add_sub_of_le hl] at h
  have valid (j : ℕ) (hj : j < 32) :
      Encloses ((v.cached l u).get (i-l+j)) w.H (table pre rs) (siteQ (q.origin + i*step) step j) := by
    have hm : i-l+j < u-l+31 := by omega
    have he : siteQ (q.origin + i*step) step j = v.base l + elapsed (i-l+j) := by
      change siteQ _ _ _ = siteQ (q.origin+l*step) step 0 + elapsed (i-l+j)
      unfold siteQ elapsed
      rw [Nat.cast_add,Nat.cast_sub hl]
      push_cast
      ring
    simp only [Program.cached,cache_at _ hm,he]
    exact program_read w q pre tree l _ _ hm
  have g := window_sound hH valid h
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at g
  exact g

theorem cells (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs)
    (h : (program w q pre tree).Passed) : w.Cells q (table pre rs) := by
  intro hH i hi
  rcases h i (Nat.zero_le _) hi with direct|⟨_,_,hl,hu,ok⟩
  · exact guard_of_test w q pre tree hH direct
  · exact fast_guard w q pre tree hH hl hu ok

#print axioms cells
end Psi094.Final.Eval.Fourier
