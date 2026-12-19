import Direct300.Schedule
import Psi094.Shard.Seal
import Psi094.Tail.Count

/-! All fresh Direct300 rows share the same Q80 denominator. The independent
prefix below 16,384 retains the original denominators of its certified boxes. -/
namespace Direct300.Fine
open Buthe Buthe.StageTwo Buthe.StageTwo.Opt
open Buthe.Opt.OneShotZeroBracket Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.Stage2ClosedWindowDemo Buthe.Opt.Stage2TopWindowGlue
open Psi094.Shard (Data span inside inside_append inside_check)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 262144

abbrev den := Direct300.unitD

def signed (p : ℕ × Bool) : Prop :=
  if p.2 then Zeta.hardyZ ((p.1:ℝ)/den) < 0 else 0 < Zeta.hardyZ ((p.1:ℝ)/den)

def HasRoot (p : ℕ × ℕ) : Prop :=
  ∃ t ∈ Set.Ioo ((p.1:ℝ)/den) ((p.2:ℝ)/den),
    riemannZeta (1/2 + Complex.I*(t:ℂ)) = 0

structure Sheet (lo hi n w : ℕ) (xs : Data) : Prop where
  order : lo ≤ hi
  separated : inside (lo*den) (hi*den) xs = true
  roots : ∀ x ∈ xs, HasRoot x
  count : xs.length = n
  width : span xs = w

variable {a b c u v w n m r s l h : ℕ} {xs ys : Data}

theorem Sheet.append (p : Sheet a b n r xs) (q : Sheet b c m s ys) :
    Sheet a c (n+m) (r+s) (xs++ys) := by
  refine ⟨p.order.trans q.order,
    inside_append (Nat.mul_le_mul_right _ p.order) (Nat.mul_le_mul_right _ q.order)
      p.separated q.separated, ?_, ?_, ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (p.roots t) (q.roots t)
  · rw [List.length_append,p.count,q.count]
  · rw [← p.width,← q.width]
    simp only [span,List.map_append,List.sum_append]

def Sealed (a b n : ℕ) (xs : Data) : Prop :=
  ValidWideZeroList a b (xs.map (wideBoxOfRat den)) ∧
  ZetaWindow.count (a:ℝ) (b:ℝ) = n

theorem Sheet.seal (s : Sheet a b n w xs) (left : l ≤ ZetaWindow.count 0 (a:ℝ))
    (right : ZetaWindow.count 0 (b:ℝ) ≤ h) (enough : h ≤ l+n) :
    Sealed a b n xs := by
  have geom : checkOneShotGeomAux (a*den) (b*den) xs = true :=
    (inside_check _ _ _).symm.trans s.separated
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (a:ℝ) ≤ b := by exact_mod_cast s.order
  have total := ZetaWindow.count_append ha hb
  have upper : ZetaWindow.count (a:ℝ) (b:ℝ) ≤ n := by omega
  have valid := validWideZeroList_of_oneShot (lo:=a) (hi:=b) (den:=den)
    (by decide) geom s.roots (upper.trans_eq s.count.symm)
  have eq := count_eq_length_of_validWideZeroList_simple valid (by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    rfl)
  rw [List.length_map,s.count] at eq
  exact ⟨valid,eq⟩

theorem Sealed.extend (s : Sealed a b n xs) (hab : a ≤ b)
    (left : ZetaWindow.count 0 (a:ℝ) = l) :
    ZetaWindow.count 0 (b:ℝ) = l+n := by
  rw [← ZetaWindow.count_append (Nat.cast_nonneg a : (0:ℝ) ≤ a)
    (by exact_mod_cast hab : (a:ℝ) ≤ b),left,s.2]

section
open Native Enclosure
variable {x y i j : Nat} {ps : Data} {ts : List TuringStep}

theorem lower (s : Sheet x a m w ps)
    (sub : checkStepsGainsSubseq ts ps = true)
    (ok : checkTuringLowerGains (Psi094.Tail.anchor i j) den (x*den) (a*den) n ts = true) :
    n ≤ ZetaWindow.count 0 (a:ℝ) := by
  have h := checkTuringLowerGains_sound (Psi094.Tail.anchor_valid i j)
    (fun st hst g hg => s.roots g (checkStepsGainsSubseq_sound sub st hst g hg)) ok
  have hh : ((a*den:Nat):ℝ)/(den:ℝ) = a := by
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (by norm_num [den])]
  rw [hh] at h
  exact_mod_cast h.trans (ZetaWindow.open_prefix_le_count _)

theorem upper (s : Sheet b y m w ps)
    (sub : checkStepsGainsSubseq ts ps = true)
    (ok : checkTuringUpperGains (Psi094.Tail.anchor i j) den (b*den+1) n ts = true) :
    ZetaWindow.count 0 (b:ℝ) ≤ n := by
  have h := checkTuringUpperGains_sound (Psi094.Tail.anchor_valid i j)
    (fun st hst g hg => s.roots g (checkStepsGainsSubseq_sound sub st hst g hg)) ok
  have hh : (b:ℝ) < ((b*den+1:Nat):ℝ)/(den:ℝ) := by
    apply (lt_div_iff₀ (by norm_num [den] : (0:ℝ)<(den:ℝ))).mpr
    push_cast
    linarith
  exact_mod_cast (ZetaWindow.count_prefix_le_N hh).trans h
end

end Direct300.Fine
