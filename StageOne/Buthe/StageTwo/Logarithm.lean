import Buthe.StageTwo.LogTail

namespace Buthe.StageTwo.LogSeries

def approx (z : PosRat) (n : Nat) := Geometric.partialSum (term z) n

theorem term_mono {x y : PosRat} (h : x ≤ y) (n : Nat) : term x n ≤ term y n :=
  PosRat.mul_mono (PosRat.pow_mono h _) (PosRat.le_refl _)

theorem approx_mono {x y : PosRat} (h : x ≤ y) (n : Nat) : approx x n ≤ approx y n := by
  induction n with
  | zero => exact PosRat.le_refl _
  | succ n ih => exact PosRat.add_mono ih (term_mono h n)

theorem stageOne_series_tail (z : PosRat) (hz : z ≤ ⟨1,3,by decide⟩) (n : Nat) :
    Geometric.partialSum (fun k => term z (6+k)) n ≤ (⟨3,2*(13*3^13),by decide⟩ : PosRat) := by
  let third : PosRat := ⟨1,3,by decide⟩
  have ratio : z.mul z ≤ (⟨1,1+8,by decide⟩ : PosRat) :=
    PosRat.le_trans (PosRat.mul_mono hz hz) (by decide +kernel)
  have termUp : (term z 6).mul (⟨1+8,8,by decide⟩ : PosRat) ≤
      (term third 6).mul (⟨1+8,8,by decide⟩ : PosRat) :=
    PosRat.mul_mono (term_mono hz 6) (PosRat.le_refl _)
  exact within_budget z 1 8 (by decide) 6 _ ratio (PosRat.le_trans termUp (by decide +kernel)) n

end Buthe.StageTwo.LogSeries
