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

def nodeCheck (p : Program) (l : ℕ) (read : ℕ → Reading) (j : ℕ) : Bool :=
  let w := p.direct.band
  checkWindow w.H (p.direct.sums.room w) (p.direct.lattice.origin + (l+j)*step)
    ((List.range 32).map fun k => read (j+k))

def fast (p : Program) (l u : ℕ) : Bool :=
  let read := p.cached l u
  l < u && (List.range (u-l)).all (p.nodeCheck l read.get)

def checkUsing (p : Program) (l u : ℕ) (read : ℕ → Reading) : Bool :=
  l < u && (List.range (u-l)).all fun j =>
    p.nodeCheck l read j || p.direct.test (l+j)

def check (p : Program) (l u : ℕ) : Bool :=
  let read := p.cached l u
  p.checkUsing l u read.get

def lane (s : Bundle) (width j : ℕ) (hj : j < 4) :=
  let v := s.output width j hj
  cache (width+31) v.read

def checkFour (p : Program) (l u width : ℕ) : Bool :=
  let s := p.group l width
  l+3*width < u && u ≤ l+4*width &&
    (List.finRange 4).all fun j =>
      p.checkUsing (l+j.val*width) (min u (l+(j.val+1)*width)) (lane s width j.val j.isLt).get

inductive SourceAt (p : Program) (i : ℕ) : ℕ → (ℕ → Reading) → Prop
  | single {a b : ℕ} (lo : a ≤ i) (hi : i < b) :
      SourceAt p i a (p.cached a b).get
  | group {l w j : ℕ} (hj : j < 4) (lo : l+j*w ≤ i) (hi : i < l+(j+1)*w) :
      SourceAt p i (l+j*w) (lane (p.group l w) w j hj).get

def Span (p : Program) (l u : ℕ) : Prop :=
  ∀ i, l ≤ i → i < u → p.direct.test i = true ∨
    ∃ a f, p.SourceAt i a f ∧ p.nodeCheck a f (i-a) = true

def Passed (p : Program) := p.Span 0 p.direct.lattice.cells

variable {p : Program} {a b c : ℕ}

theorem Span.join (h : p.Span a b) (g : p.Span b c) : p.Span a c := by
  intro i lo hi
  exact (lt_or_ge i b).elim (h i lo) (fun hj => g i hj hi)

theorem fast_checked (h : p.fast a b = true) : p.Span a b := by
  intro i lo hi
  exact .inr ⟨a,_,.single lo hi,List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    (i-a) (List.mem_range.mpr (by omega))⟩

theorem checked (h : p.check a b = true) : p.Span a b := by
  intro i lo hi
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    (i-a) (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp ok with hf|hd
  · exact .inr ⟨a,_,.single lo hi,hf⟩
  · rw [Nat.add_sub_of_le lo] at hd
    exact .inl hd

theorem checked_four {w : ℕ} (h : p.checkFour a b w = true) : p.Span a b := by
  intro i lo hi
  obtain ⟨hb,hf⟩ := Bool.and_eq_true_iff.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
  have laneNo : ∃ j < 4, a+j*w ≤ i ∧ i < a+(j+1)*w := by
    by_cases e : i < a+w
    · exact ⟨0,by decide,by omega,by omega⟩
    by_cases f : i < a+2*w
    · exact ⟨1,by decide,by omega,by omega⟩
    by_cases g : i < a+3*w
    · exact ⟨2,by decide,by omega,by omega⟩
    exact ⟨3,by decide,by omega,by omega⟩
  obtain ⟨j,hj,hl,hu⟩ := laneNo
  have result := List.all_eq_true.mp hf ⟨j,hj⟩ (List.mem_finRange _)
  change p.checkUsing (a+j*w) (min b (a+(j+1)*w)) (lane (p.group a w) w j hj).get = true at result
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp result).2 (i-(a+j*w))
    (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp ok with batch|direct
  · exact .inr ⟨_,_,.group hj hl hu,batch⟩
  · rw [Nat.add_sub_of_le hl] at direct
    exact .inl direct

theorem passed (h : p.Span 0 p.direct.lattice.cells) : p.Passed := h

end Program

theorem from_source (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) {l i : ℕ} {f : ℕ → Reading}
    (h : (program w q pre tree).SourceAt i l f) (j : ℕ) (hj : j < 32) :
    Encloses (f (i-l+j)) w.H (table pre rs)
      (siteQ (q.origin+i*step) step j) := by
  have he (c : ℕ) (hl : c ≤ i) : siteQ (q.origin+i*step) step j =
      (program w q pre tree).base c + elapsed (i-c+j) := by
    change siteQ _ _ _ = siteQ (q.origin+c*step) step 0 + elapsed (i-c+j)
    unfold siteQ elapsed
    rw [Nat.cast_add,Nat.cast_sub hl]
    push_cast
    ring
  cases h with
  | @single _ b hl hu =>
    have hm : i-l+j < b-l+31 := by omega
    rw [he l hl]
    unfold Program.cached
    rw [cache_at _ hm]
    exact program_read w q pre tree l (b-l+31) (i-l+j) hm
  | @group a width k hk hl hu =>
    have hm : i-(a+k*width)+j < width+31 := by rw [Nat.add_mul,one_mul] at hu;omega
    rw [he (a+k*width) hl]
    unfold Program.lane
    rw [cache_at _ hm]
    exact group_read w q pre tree a width k (i-(a+k*width)+j) hk hm

theorem fast_guard (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) (hH : 0 < w.H)
    {l i : ℕ} {f : ℕ → Reading} (src : (program w q pre tree).SourceAt i l f)
    (h : (program w q pre tree).nodeCheck l f (i-l) = true) :
    Guarded w.H (table pre rs) (w.room (table pre rs))
      ((q.origin:ℝ)+i*(step:ℝ)) step := by
  let v := program w q pre tree
  have hl : l ≤ i := by cases src <;> assumption
  have hr : v.direct.sums.room v.direct.band = w.room (table pre rs) := by
    change (source w.H pre tree).room w = _
    rw [source_eq]
    rfl
  change checkWindow w.H (v.direct.sums.room v.direct.band)
      (q.origin + (↑l + ↑(i-l):ℚ)*step)
      ((List.range 32).map fun j => f (i-l+j)) = true at h
  rw [hr,← Nat.cast_add,Nat.add_sub_of_le hl] at h
  have g := window_sound hH (from_source w q pre tree src) h
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_natCast] at g
  exact g

theorem cells (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs)
    (h : (program w q pre tree).Passed) : w.Cells q (table pre rs) := by
  intro hH i hi
  rcases h i (Nat.zero_le _) hi with direct|⟨_,_,src,ok⟩
  · exact guard_of_test w q pre tree hH direct
  · exact fast_guard w q pre tree hH src ok

#print axioms cells
end Psi094.Final.Eval.Fourier
