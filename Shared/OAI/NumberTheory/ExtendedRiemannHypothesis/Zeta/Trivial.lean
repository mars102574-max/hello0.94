module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Uniqueness
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticDedekind
import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero

public section

open NumberField
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable [Thesis.LTheory.{0}] (K : Type) [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Artin in
theorem trivialL_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (1 : Hecke K).L ∅ s = dedekindZeta K s := by
  refine ((1 : Hecke K).L_empty_hasProd hs).unique ?_
  simpa [Hecke.eulerDen, Dedekind.weight] using Dedekind.euler K hs

theorem exists_of_trivialL : ∃ g, IsContinuation K g := by
  let ψ : Hecke K := 1
  let f := (· - 1) * ψ.L ∅
  let g := toMeromorphicNFOn f Set.univ
  have ha (s : ℂ) : AnalyticAt ℂ (· - 1) s := by fun_prop
  have hf : MeromorphicOn f Set.univ :=
    fun s _ => (ha s).meromorphicAt.mul (ψ.L_meromorphicAt ∅ s)
  have hf' (s : ℂ) (hs : s ≠ 1) : AnalyticAt ℂ f s :=
    (ha s).mul (ψ.L_analyticAt ∅ (fun _ => hs))
  have hg (s : ℂ) : MeromorphicNFAt g s :=
    meromorphicNFOn_toMeromorphicNFOn f _ (Set.mem_univ s)
  have ho : meromorphicOrderAt g 1 = 0 := by
    rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ 1),
      meromorphicOrderAt_mul (ha 1).meromorphicAt (ψ.L_meromorphicAt ∅ 1),
      meromorphicOrderAt_id_sub_const, ψ.L_order_one, ite_eq_left (show ψ = 1 from rfl)]
    norm_num
  refine ⟨g, ?_, (hg 1).meromorphicOrderAt_eq_zero_iff.mp ho, ?_⟩
  · intro s
    refine ((hg s).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
    by_cases hs : s = 1
    · rw [hs, ho]
    · rw [meromorphicOrderAt_toMeromorphicNFOn hf (Set.mem_univ s)]
      exact (hf' s hs).meromorphicOrderAt_nonneg
  · intro s hs
    have ne : s ≠ 1 := by rintro rfl; simp at hs
    rw [← trivialL_eq_dedekindZeta K hs]
    change toMeromorphicNFOn f Set.univ s = f s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf (Set.mem_univ s),
      toMeromorphicNFAt_eq_self.mpr (hf' s ne).meromorphicNFAt]

variable {K}

theorem IsContinuation.meromorphicZeta_eq_L {g : ℂ → ℂ} (hg : IsContinuation K g) :
    meromorphicZeta g = (1 : Hecke K).L ∅ := by
  let ψ : Hecke K := 1
  funext s
  exact Thesis.mero_eval (hg.meromorphicNFAt s) (ψ.L_meromorphicNFAt ∅ s)
    (hg.meromorphic_unique (ψ.L_meromorphicOn ∅)
      (fun _ hs => trivialL_eq_dedekindZeta K hs) s)

end OAI.NumberTheory.ExtendedRiemannHypothesis
