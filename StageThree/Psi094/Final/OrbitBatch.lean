import Psi094.Final.Spectrum
import Mathlib.Tactic.IntervalCases

namespace Psi094.Final.Eval.Fourier
open Buthe Buthe.StageTwo.Opt.OSBridge Buthe.Opt.OneShotZeroBracket
set_option autoImplicit false
set_option maxHeartbeats 1600000

def Spectrum.advance (s : Spectrum) (w : FixedDisk) : Spectrum :=
  ⟨s.bins.advance w,s.mass⟩

theorem Spectrum.Models.advance {s : Spectrum} {d m : ℕ} {z : ℂ} {w : FixedDisk} {r : ℂ}
    (h : s.Models d m z) (hw : w.Covers r) (hr : ‖r‖ = 1) :
    (s.advance w).Models d m (z*r) := by
  obtain ⟨u,h₁,h₂⟩ := h
  refine ⟨u*r,h₁.advance hw hr,?_⟩
  rw [mul_right_comm u r,← sub_mul,norm_mul,hr,mul_one]
  exact h₂

def Pair.advance (p : Pair) (w : FixedDisk) : Pair :=
  ⟨p.plus.advance w,p.minus.advance w⟩

theorem Pair.Matches.advance {s : Pair} {H d m : ℕ} {a h : ℚ} {b : ZeroBox}
    {w : FixedDisk} (hs : s.Matches H d m a [b])
    (hw : w.Covers (expI (↑(mid H b * h):ℝ))) :
    (s.advance w).Matches H d m (a+h) [b] := by
  intro neg
  have h₀ := (hs neg).advance hw (norm_expI _)
  have he : (s.advance w).select neg = (s.select neg).advance w := by cases neg <;> rfl
  rw [he]
  simp only [signal,List.map_singleton,List.sum_singleton,Spectrum.tone] at h₀ ⊢
  rw [mul_assoc,← expI_add] at h₀
  have e : (mid H b:ℝ) * ((↑(a+elapsed m)):ℝ) + (↑(mid H b * h):ℝ) =
      (mid H b:ℝ) * ((↑(a+h+elapsed m)):ℝ) := by push_cast;ring
  rwa [e] at h₀

structure Bundle where
  first : Pair
  second : Pair
  third : Pair
  fourth : Pair

namespace Bundle

def empty : Bundle := ⟨.empty,.empty,.empty,.empty⟩

def get (s : Bundle) (j : ℕ) (_ : j < 4) : Pair :=
  match j with
  | 0 => s.first
  | 1 => s.second
  | 2 => s.third
  | _ => s.fourth

def add (s r : Bundle) : Bundle :=
  ⟨s.first.add r.first,s.second.add r.second,s.third.add r.third,s.fourth.add r.fourth⟩

def single (H d : ℕ) (a h : ℚ) (b : ZeroBox) : Bundle :=
  let w := FixedDisk.encode (rot (mid H b*h))
  let v₀ := pair H d a b
  let v₁ := v₀.advance w
  let v₂ := v₁.advance w
  ⟨v₀,v₁,v₂,v₂.advance w⟩

def collect (H d : ℕ) (a h : ℚ) (xs : List ZeroBox) : Bundle :=
  xs.foldr (fun b r => (single H d a h b).add r) empty

def chunks (H d : ℕ) (a h : ℚ) {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) : Bundle :=
  match tree with
  | .leaf xs => collect H d a h (xs.map (wideBoxOfRat Direct300.Fine.den))
  | .join l r => (chunks H d a h l).add (chunks H d a h r)

def Matches (s : Bundle) (H d m : ℕ) (a h : ℚ) (xs : List ZeroBox) : Prop :=
  ∀ (j : ℕ) (hj : j < 4), (s.get j hj).Matches H d m (a+j*h) xs

theorem Matches.add {s r : Bundle} {H d m : ℕ} {a h : ℚ} {xs ys : List ZeroBox}
    (hs : s.Matches H d m a h xs) (hr : r.Matches H d m a h ys) :
    (s.add r).Matches H d m a h (xs++ys) := by
  intro j hj
  have e : (s.add r).get j hj = (s.get j hj).add (r.get j hj) := by interval_cases j <;> rfl
  rw [e]
  exact (hs j hj).add (hr j hj)

theorem single_ok {d m : ℕ} (hm : m < size d) (H : ℕ) (a h : ℚ) (b : ZeroBox) :
    (single H d a h b).Matches H d m a h [b] := by
  have f : (pair H d a b).Matches H d m a [b] := by
    intro neg
    rw [signal,List.map_singleton,List.sum_singleton]
    cases neg <;> exact Spectrum.singleton_ok (le_max_left _ _) hm H _ a _
  have w := FixedDisk.encode_ok (rot_ok (mid H b*h))
  have g := f.advance (h:=h) w
  have i := g.advance (h:=h) w
  have k := i.advance (h:=h) w
  intro j hj
  interval_cases j
  · rw [Nat.cast_zero,zero_mul,add_zero]
    exact f
  · rw [Nat.cast_one,one_mul]
    exact g
  · rw [show a+((2:ℕ):ℚ)*h = a+h+h by push_cast;ring]
    exact i
  · rw [show a+((3:ℕ):ℚ)*h = a+h+h+h by push_cast;ring]
    exact k

theorem collect_ok {d m : ℕ} (hm : m < size d) (H : ℕ) (a h : ℚ) (xs : List ZeroBox) :
    (collect H d a h xs).Matches H d m a h xs := by
  induction xs with
  | nil =>
    intro j hj neg
    interval_cases j <;> cases neg <;> exact Spectrum.empty_ok d m
  | cons b xs ih => exact (single_ok hm H a h b).add ih

theorem chunks_ok {d m : ℕ} (hm : m < size d) (H : ℕ) (a h : ℚ)
    {rs : Psi094.Shard.Data} (tree : Direct300.Pages rs) :
    (chunks H d a h tree).Matches H d m a h (rs.map (wideBoxOfRat Direct300.Fine.den)) := by
  induction tree with
  | leaf => exact collect_ok hm _ _ _ _
  | join _ _ l r => rw [List.map_append];exact l.add r

end Bundle
end Psi094.Final.Eval.Fourier
