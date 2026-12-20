import Psi094.Final.OrbitBatch
import Psi094.Final.SweepGrid

namespace Psi094.Final.Eval.Fourier
open Buthe Buthe.Opt.OneShotZeroBracket
set_option autoImplicit false
set_option maxHeartbeats 1800000

def level (count : ℕ) := (16*count-1).log2+1

theorem padded (count : ℕ) : 16*count ≤ size (level count) := by
  have h : 16*count-1 < size (level count) := Nat.lt_log2_self
  omega

def chunks (H d : ℕ) (a : ℚ) {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) : Pair :=
  match tree with
  | .leaf xs => collect H d a (xs.map (wideBoxOfRat Direct300.Fine.den))
  | .join l r => (chunks H d a l).add (chunks H d a r)

theorem chunks_ok {d m : ℕ} (hm : m < size d) (H : ℕ) (a : ℚ)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) :
    (chunks H d a tree).Matches H d m a (rs.map (wideBoxOfRat Direct300.Fine.den)) := by
  induction tree with
  | leaf => exact collect_ok hm _ _ _
  | join _ _ l r => rw [List.map_append];exact l.add r

structure Output (d : ℕ) where
  plus : Tree.Frame d
  minus : Tree.Frame d
  posMass : ℚ
  negMass : ℚ

def Pair.execute (v : Pair) (d : ℕ) : Output d :=
  ⟨Tree.fft d v.plus.bins,Tree.fft d v.minus.bins,v.plus.mass,v.minus.mass⟩

def Output.read {d : ℕ} (v : Output d) (m : ℕ) : Reading :=
  let p := Spectrum.realPart d m v.posMass v.plus
  let n := Spectrum.realPart d m v.negMass v.minus
  ⟨p.1 && n.1,p.2,n.2⟩

def Encloses (r : Reading) (H : ℕ) (xs : List ZeroBox) (t : ℚ) :=
  r.plus.Covers (Continuous.side H Weight.piC xs t) ∧
  r.minus.Covers (Continuous.side H (-Weight.piC) xs t)

theorem Pair.Matches.read {s : Pair} {H d m : ℕ} {a : ℚ} {xs : List ZeroBox}
    (h : s.Matches H d m a xs) :
    Encloses ((s.execute d).read m) H xs (a+elapsed m) := by
  have hp := (h false).realPart
  have hn := (h true).realPart
  rw [signal_real,show tilt false = piQ from rfl,pi_cast] at hp
  rw [signal_real,show tilt true = -piQ from rfl,Rat.cast_neg,pi_cast] at hn
  exact ⟨hp,hn⟩

structure Program where
  direct : Job
  prepare : ℕ → ℚ → Pair
  four : ℕ → ℚ → ℚ → Bundle

def program (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) : Program :=
  ⟨job w q pre tree, fun d a => (collect w.H d a pre).add (chunks w.H d a tree),
    fun d a h => (Bundle.collect w.H d a h pre).add (Bundle.chunks w.H d a h tree)⟩

def Program.base (v : Program) (l : ℕ) : ℚ :=
  siteQ (v.direct.lattice.origin + l * step) step 0

def Program.run (v : Program) (l count : ℕ) : Output (level count) :=
  (v.prepare (level count) (v.base l)).execute (level count)

theorem program_read (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) (l count m : ℕ) (hm : m < count) :
    let v := program w q pre tree
    Encloses ((v.run l count).read m) w.H (table pre rs) (v.base l + elapsed m) := by
  have h : m < size (level count) := lt_of_lt_of_le (by omega) (padded count)
  intro v
  exact ((collect_ok h w.H (v.base l) pre).add (chunks_ok h w.H (v.base l) tree)).read

def Program.group (v : Program) (l width : ℕ) : Bundle :=
  v.four (level (width+31)) (v.base l) (elapsed width)

def Bundle.output (s : Bundle) (width j : ℕ) (hj : j < 4) :=
  (s.get j hj).execute (level (width+31))

def Bundle.output? (s : Bundle) (width j : ℕ) :=
  if hj : j < 4 then some (s.output width j hj) else none

theorem group_read (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) (l width j m : ℕ)
    (hj : j < 4) (hm : m < width+31) :
    let v := program w q pre tree
    Encloses (((v.group l width).output width j hj).read m) w.H (table pre rs)
      (v.base (l+j*width) + elapsed m) := by
  have h : m < size (level (width+31)) :=
    lt_of_lt_of_le (by omega) (padded (width+31))
  intro v
  have he : v.base (l+j*width) = v.base l + j*elapsed width := by
    unfold Program.base siteQ elapsed
    push_cast
    ring
  rw [he]
  exact (((Bundle.collect_ok h w.H (v.base l) (elapsed width) pre).add
    (Bundle.chunks_ok h w.H (v.base l) (elapsed width) tree)) j hj).read

theorem factor_limit {count m : ℕ} (hm : m < count) :
    factor (level count) m < 1/10^20 := by
  let d := level count
  have hs : (0:ℚ) < size d := by exact_mod_cast size_pos d
  have hi : (16:ℚ)*m ≤ size d := by
    exact_mod_cast (Nat.mul_le_mul_left 16 hm.le).trans (padded count)
  have hp : 0 ≤ unitArg d m := div_nonneg
    (mul_nonneg tau_range.1.le (Nat.cast_nonneg m)) hs.le
  have hu : unitArg d m ≤ 7/16 := by
    apply (div_le_iff₀ hs).mpr
    linarith [mul_le_mul_of_nonneg_right tau_range.2.le (Nat.cast_nonneg m)]
  have eq : factor d m = (unitArg d m)^32/557551170 := by
    rw [← phase_step]
    unfold factor
    ring
  rw [show level count = d from rfl,eq]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp hu 32)
    (by norm_num : (0:ℚ) ≤ 557551170)) ?_
  norm_num

theorem overlap {a b : Ball} {v : ℝ} (ha : a.Covers v) (hb : b.Covers v) :
    |a.center-b.center| ≤ a.radius+b.radius := by
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  have h := abs_sub_le (a.center:ℝ) v b.center
  rw [abs_sub_comm v] at h
  exact h.trans (add_le_add ha hb)

theorem compare_direct (w : Band) (q : Lattice) (pre : List ZeroBox)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) (l count m : ℕ) (hm : m < count)
    (ok : allowed w.H ((program w q pre tree).base l + elapsed m) (table pre rs) = true) :
    let job := program w q pre tree
    let fast := (job.run l count).read m
    let direct := job.direct.read (l+m)
    |fast.plus.center-direct.plus.center| ≤ fast.plus.radius+direct.plus.radius ∧
    |fast.minus.center-direct.minus.center| ≤ fast.minus.radius+direct.minus.radius := by
  let v := program w q pre tree
  let t := v.base l + elapsed m
  have h := program_read w q pre tree l count m hm
  have e : v.direct.read (l+m) = readings w.H t (table pre rs) := by
    change (source w.H pre tree).read (siteQ q.origin step (l+m)) = _
    rw [source_eq,show siteQ q.origin step (l+m) = t by
      change siteQ q.origin step (l+m) = siteQ (q.origin+l*step) step 0 + elapsed m
      unfold siteQ elapsed
      push_cast
      ring]
    rfl
  have a := sample_sound (p:=piQ) ok
  have b := sample_sound (p:=-piQ) ok
  rw [pi_cast] at a
  rw [Rat.cast_neg,pi_cast] at b
  intro job fast direct
  change |fast.plus.center-(v.direct.read (l+m)).plus.center| ≤
      fast.plus.radius+(v.direct.read (l+m)).plus.radius ∧
    |fast.minus.center-(v.direct.read (l+m)).minus.center| ≤
      fast.minus.radius+(v.direct.read (l+m)).minus.radius
  rw [e,readings_eq]
  exact ⟨overlap h.1 a,overlap h.2 b⟩

#print axioms compare_direct
#print axioms factor_limit
end Psi094.Final.Eval.Fourier
