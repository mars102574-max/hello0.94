import Psi094.Final.Radix

namespace Psi094.Final.Eval.Fourier
open Finset Buthe.StageTwo.Opt.OSBridge
open Psi094.Interp (transfer offset)
open Psi094.Continuous (start weight)
set_option autoImplicit false
set_option maxHeartbeats 2200000

def pitch (d : ℕ) : ℚ := tau/size d/step
def elapsed (m : ℕ) : ℚ := m*step
def frac (d : ℕ) (g : ℚ) := g / pitch d
def first (d : ℕ) (g : ℚ) := ⌊frac d g⌋₊
def residue (d : ℕ) (g : ℚ) := frac d g - first d g

theorem pitch_pos (d : ℕ) : 0 < pitch d := by
  have ht := tau_range.1
  unfold pitch step size
  positivity

theorem indexing {d : ℕ} {g : ℚ} (hg : 0 ≤ g) :
    0 ≤ residue d g ∧ residue d g < 1 ∧
    g = pitch d * ((first d g:ℚ) + residue d g) := by
  have hf := div_nonneg hg (pitch_pos d).le
  have h : 0 ≤ frac d g := hf
  refine ⟨sub_nonneg.mpr (Nat.floor_le h),?_,?_⟩
  · unfold residue first
    linarith [Nat.lt_floor_add_one (frac d g)]
  · unfold residue frac
    rw [add_sub_cancel,mul_div_cancel₀ _ (pitch_pos d).ne']

theorem phase_step (d m : ℕ) : pitch d * elapsed m = unitArg d m := by
  unfold pitch elapsed unitArg step
  ring

def shifted (d m : ℕ) (g : ℚ) : ℚ := (g+15*pitch d)*elapsed m

def rawQ (x : ℚ) (j : ℕ) := (Psi094.Continuous.bin j:ℚ) / ((j:ℚ)-15-x)
def sumQ (x : ℚ) := ∑ j ∈ range 32, rawQ x j
def weightQ (x : ℚ) (j : ℕ) := rawQ x j / sumQ x

theorem weight_cast (x : ℚ) (j : ℕ) : (weightQ x j:ℝ) = weight x j := by
  unfold weightQ sumQ rawQ weight Psi094.Continuous.total Psi094.Continuous.raw
    Psi094.Continuous.dist
  push_cast
  rfl

def adjusted (k : ℕ) (a : Disk) : Disk :=
  a.spin ⟨1,0,k*tauErr,true⟩

theorem adjusted_ok {d m : ℕ} (hm : m < size d) (k : ℕ)
    {a : Disk} {z : ℂ} (ha : a.Covers z) :
    Tree.Tracks m d (Tree.basis (adjusted k a) d k)
      (z * expI ((k:ℝ) * unitArg d m)) := by
  let v := (k:ℝ) * ((unitArg d m:ℝ) - angle d m)
  have h₁ : (Disk.mk 1 0 (k*tauErr) true).Covers (expI v) := by
    unfold Disk.Covers Disk.val
    simp only [Rat.cast_one,Rat.cast_zero,Rat.cast_mul,Rat.cast_natCast,
      show (⟨1,0⟩:ℂ) = 1 from rfl]
    rw [← expI_zero]
    refine (norm_expI_sub_expI_le _ _).trans ?_
    rw [zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact mul_le_mul_of_nonneg_left (twist_error hm) (Nat.cast_nonneg _)
  have t := Tree.basis_ok (ha.spin h₁ (norm_expI _)) d m k
  have e : root d m ^ k = expI ((k:ℝ) * angle d m) := by
    unfold root expI
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e,mul_assoc,← expI_add,show v+(k:ℝ)*angle d m = k*(unitArg d m:ℝ) by dsimp [v];ring] at t
  exact t

def scatter (d k : ℕ) (a : Disk) (w : ℕ → ℚ) : ℕ → Tree
  | 0 => .empty
  | n+1 => (scatter d k a w n).merge (Tree.basis (adjusted (k+n) (a.timesQ (w n))) d (k+n))

theorem scatter_ok {d m : ℕ} (hm : m < size d) {a : Disk} {z : ℂ}
    (ha : a.Covers z) (k : ℕ) (x : ℚ) (n : ℕ) :
    Tree.Tracks m d (scatter d k a (weightQ x) n)
      (∑ j ∈ range n, ((weight x j:ℝ):ℂ)*z*expI ((↑(k+j):ℝ)*unitArg d m)) := by
  induction n with
  | zero => rw [sum_range_zero];exact .empty _
  | succ n ih =>
    rw [sum_range_succ,scatter]
    have h := adjusted_ok hm (k+n) (ha.timesQ (weightQ x n))
    rw [weight_cast] at h
    exact ih.merge h

def bins (d : ℕ) (g : ℚ) (a : Disk) : Tree :=
  let k := first d g
  let x := residue d g
  if x = 0 then Tree.basis (adjusted (k+15) a) d (k+15)
  else
    let norm := sumQ x
    scatter d k a (fun j => rawQ x j / norm) 32

theorem bins_ok {d m : ℕ} (hm : m < size d) {a : Disk} {z : ℂ}
    (ha : a.Covers z) {g : ℚ} (hg : 0 ≤ g) :
    ∃ u, Tree.Tracks m d (bins d g a) u ∧
      ‖u - z*expI (shifted d m g)‖ ≤ ‖z‖ *
        ((pitch d:ℝ)/557551170 * ((pitch d:ℝ)*elapsed m)^31 * elapsed m) := by
  obtain ⟨lo,hi,e⟩ := indexing (d:=d) hg
  have hp : (0:ℝ) ≤ pitch d := by exact_mod_cast (pitch_pos d).le
  have ht : (0:ℝ) ≤ elapsed m := by unfold elapsed step; positivity
  by_cases hx : residue d g = 0
  · have he : (↑(first d g+15):ℝ)*unitArg d m = (shifted d m g:ℝ) := by
      rw [← phase_step]
      unfold shifted
      have r : (g:ℝ) = (pitch d:ℝ)*first d g := by
        rw [hx,add_zero] at e
        exact_mod_cast e
      push_cast
      linear_combination -(elapsed m:ℝ)*r
    have v := adjusted_ok hm (first d g+15) ha
    rw [he] at v
    simp only [bins,hx,ite_true]
    refine ⟨_,v,?_⟩
    rw [sub_self,norm_zero]
    positivity
  have h1 : (0:ℝ) < residue d g := by exact_mod_cast lt_of_le_of_ne lo (Ne.symm hx)
  have h2 : (residue d g:ℝ) < 1 := by exact_mod_cast hi
  have eq (j : ℕ) : (↑(first d g+j):ℝ)*unitArg d m =
      (shifted d m g:ℝ) + offset (start (residue d g) (pitch d)) (pitch d) j * elapsed m := by
    rw [← phase_step]
    unfold shifted offset start
    have r := congrArg (fun x : ℚ => (x:ℝ)) e
    push_cast at r ⊢
    linear_combination -(elapsed m:ℝ)*r
  let s := transfer 31 (start (residue d g) (pitch d)) (pitch d) (weight (residue d g)) (elapsed m)
  have hsum : (∑ j ∈ range 32, ((weight (residue d g) j:ℝ):ℂ)*z*
      expI ((↑(first d g+j):ℝ)*unitArg d m)) = z * expI (shifted d m g) * s := by
    unfold s transfer
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eq,expI_add]
    ring
  simp only [bins,ite_eq_right hx]
  refine ⟨_,scatter_ok hm ha (first d g) (residue d g) 32,?_⟩
  rw [hsum,← mul_sub_one,norm_mul,norm_mul,norm_expI,mul_one]
  exact mul_le_mul_of_nonneg_left (Continuous.error h1 h2 hp ht le_rfl) (norm_nonneg _)

end Psi094.Final.Eval.Fourier
