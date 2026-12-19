module

public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Petersson
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open scoped ModularForm
open MeasureTheory

structure SiegelDomain (Γ : Subgroup SL(2, ℤ)) where
  carrier : Set ℍ
  measurableSet : MeasurableSet carrier
  unique : ∀ z : ℍ, ∃! g : Γ, (g : SL(2, ℤ)) • z ∈ carrier
  covered : ∃ S : Finset SL(2, ℤ),
    carrier ⊆ ⋃ g ∈ S, (fun z : ℍ => g • z) '' ModularGroup.fd
  finite : volume carrier < ⊤
  pos : 0 < volume.real carrier

class DomainSpec : Prop where
  nonempty (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {M : ℕ} (hM : 5 ≤ M)
    (h : Γ ≤ Gamma1 M) : Nonempty (SiegelDomain Γ)

structure BoundedAutomorphic (f : ℍ → ℂ) : Prop where
  continuous : Continuous f
  bounded : ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ * z.im ≤ C
  invariant : ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧ ∀ g ∈ Γ, f ∣[(2:ℤ)] g = f

local notation "liftGL" => Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)

class BoundedSpec : Prop where
  zero : BoundedAutomorphic 0
  add {f g} : BoundedAutomorphic f → BoundedAutomorphic g → BoundedAutomorphic (f + g)
  smul {f} (c : ℂ) : BoundedAutomorphic f → BoundedAutomorphic (c • f)
  slash {f} (g : GL (Fin 2) ℚ) :
    BoundedAutomorphic f → BoundedAutomorphic (f ∣[(2:ℤ)] (liftGL g))
  cusp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2) :
    BoundedAutomorphic f

def ExtendsMean (L : (ℍ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (F : SiegelDomain Γ)
    (h : ℍ → ℂ), Continuous h → (∃ C, ∀ z, ‖h z‖ ≤ C) →
    (∀ g ∈ Γ, ∀ z, h (g • z) = h z) →
    L h = (∫ z in F.carrier, h z) / volume.real F.carrier

def complexMean : (ℍ → ℂ) →ₗ[ℂ] ℂ := Classical.epsilon ExtendsMean

def symmetricMean : (ℍ → ℂ) →ₗ[ℂ] ℂ where
  toFun h := (complexMean h + conj (complexMean (star h))) / 2
  map_add' f g := by simp; ring
  map_smul' c f := by simp; ring

lemma symmetricMean_star (h : ℍ → ℂ) : symmetricMean (star h) = conj (symmetricMean h) := by
  simp [symmetricMean, add_comm, map_ofNat]

def petr : (ℍ → ℂ) →ₗ⋆[ℂ] (ℍ → ℂ) →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂'ₛₗ _ _ (fun f g => symmetricMean (petersson 2 f g)) ?_ ?_ ?_ ?_
  all_goals
    intros
    first | rw [← map_add] | rw [← map_smul]
    apply congrArg
    ext z : 1
    simp [petersson]
    ring

lemma petr_apply (f g : ℍ → ℂ) : petr f g = symmetricMean (petersson 2 f g) := rfl

lemma conj_petr (f g : ℍ → ℂ) : conj (petr f g) = petr g f := by
  rw [petr_apply, ← symmetricMean_star, petr_apply]
  apply congrArg
  exact funext fun _ => (petersson_symm ..).symm

open scoped ComplexOrder in
class PetrSpec : Prop where
  extendsMean : ExtendsMean symmetricMean
  pos {f} : BoundedAutomorphic f → f ≠ 0 → 0 < petr f f
  nonneg {f} : BoundedAutomorphic f → 0 ≤ petr f f
  slash {f g} : BoundedAutomorphic f → BoundedAutomorphic g →
    ∀ A : GL (Fin 2) ℚ, petr (f ∣[(2:ℤ)] (liftGL A)) (g ∣[(2:ℤ)] (liftGL A)) =
      σ (liftGL A) (petr f g)
  cusp_eq {Γ H : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] [H.FiniteIndex]
      (h : H ≤ Γ) (F : SiegelDomain H) (f g : CuspForm Γ 2) :
    IntegrableOn (petersson 2 f g) F.carrier ∧
    petr f g = (∫ z in F.carrier, petersson 2 f g z) / volume.real F.carrier

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
