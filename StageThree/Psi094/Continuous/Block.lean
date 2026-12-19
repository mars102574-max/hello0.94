import Psi094.Continuous.Grid

/-! M contiguous tests use M+31 distinct sample sites. A common centre
and radius suffice whenever no smaller split is needed. Adjacent blocks
may freely choose different enclosures. -/
namespace Psi094.Continuous
open Buthe Buthe.Opt.Stage3ExplicitFormula Psi094.Weight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem Grid.append {H a h B : ℝ} {bs : List ZeroBox} {n m : ℕ}
    (l : Grid H bs B a h n) (r : Grid H bs B (a+n*h) h m) : Grid H bs B a h (n+m) := by
  intro k hk
  by_cases he : k < n
  · exact l k he
  have hp := r (k-n) (by omega)
  rw [Nat.cast_sub (by omega : n ≤ k),show a+n*h+((k:ℝ)-n)*h = a+k*h by ring] at hp
  exact hp

def Shared (a h c r : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, j < n+31 → |f (node a h j) - c| ≤ r

theorem Shared.span {a h c r : ℝ} {n k : ℕ} {f : ℝ → ℝ}
    (hs : Shared a h c r n f) (hk : k < n) : Span (a+k*h) h c r f := by
  intro j hj
  rw [Finset.mem_range] at hj
  have he : node (a+k*h) h j = node a h (k+j) := by
    unfold node
    push_cast
    ring
  rw [he]
  exact hs _ (by omega)

theorem shared_grid {H a h B C u r v s : ℝ} {n : ℕ} {bs : List ZeroBox}
    (hH : 0 < H) (hh : 0 ≤ h) (hc : burn H (a+n*h) ≤ C)
    (hp : Shared a h u r n (side H piC bs)) (hm : Shared a h v s n (side H (-piC) bs))
    (h1 : C - u + 10/3*r + 1/1000000 ≤ B) (h2 : C + v + 10/3*s + 1/1000000 ≤ B) :
    Grid H bs B a h n := by
  intro k hk
  have he : a+k*h+h ≤ a+n*h := by
    have hh' : (k:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    linarith only [mul_le_mul_of_nonneg_right hh' hh]
  have ht := (burn_mono hH he).trans hc
  exact ⟨u,r,v,s,hp.span hk,hm.span hk,by linarith only [h1,ht], by linarith only [h2,ht]⟩

theorem Grid.blocks {H a h B : ℝ} {n m : ℕ} {bs : List ZeroBox}
    (all : ∀ i : ℕ, i < n → Grid H bs B (a+(i*m:ℕ)*h) h m) : Grid H bs B a h (n*m) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih (fun i hi => all i (by omega))).append (all n (by omega))

#print axioms shared_grid
#print axioms Grid.blocks
end
end Psi094.Continuous
