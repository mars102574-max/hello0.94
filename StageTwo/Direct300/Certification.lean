import Direct300.Schedule
import Direct300.Fine

namespace Direct300
open Psi094.Shard Buthe.StageTwo
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {a b c l m r : ℕ} {xs ys : Psi094.Shard.Data}

/-- A row count and the two Turing bounds suffice to seal a right-closed interval. -/
structure Checked (a b l r : ℕ) (xs : Psi094.Shard.Data) : Prop where
  monotone : l ≤ r
  body : ∃ w, Fine.Sheet a b (r-l) w xs
  lower : l ≤ ZetaWindow.count 0 (a:ℝ)
  upper : ZetaWindow.count 0 (b:ℝ) ≤ r

theorem Checked.complete (h : Checked a b l r xs) : Fine.Sealed a b (r-l) xs := by
  obtain ⟨_, s⟩ := h.body
  exact s.seal h.lower h.upper (Nat.add_sub_of_le h.monotone).symm.le

theorem Checked.append (x : Checked a b l m xs) (y : Checked b c m r ys) :
    Checked a c l r (xs ++ ys) := by
  obtain ⟨u, p⟩ := x.body
  obtain ⟨v, q⟩ := y.body
  have h₁ := x.monotone
  have h₂ := y.monotone
  refine ⟨h₁.trans h₂, ⟨u+v, ?_⟩, x.lower, y.upper⟩
  rw [show r-l = (m-l)+(r-m) by omega]
  exact p.append q

/-- Each leaf needs a proof of the actual brackets and both endpoint inequalities. -/
inductive Certified : {a b l r : ℕ} → Schedule a b l r → Psi094.Shard.Data → Prop where
  | leaf {s : Slice} {ok : s.Valid} {w : ℕ} {xs : Psi094.Shard.Data}
      (receipt : Fine.Sheet s.lower s.upper s.expected w xs)
      (lower : s.prefixLo ≤ ZetaWindow.count 0 (s.lower:ℝ))
      (upper : ZetaWindow.count 0 (s.upper:ℝ) ≤ s.prefixHi) :
      Certified (.leaf s ok) xs
  | join {a b c l m r : ℕ} {p : Schedule a b l m} {q : Schedule b c m r}
      {xs ys : Psi094.Shard.Data} (left : Certified p xs) (right : Certified q ys) :
      Certified (.join p q) (xs ++ ys)

theorem Certified.checked {p : Schedule a b l r} (h : Certified p xs) :
    Checked a b l r xs := by
  induction h with
  | @leaf s ok w xs receipt lower upper =>
    have he := ok.2.1
    have n : s.prefixHi - s.prefixLo = s.expected := by omega
    exact ⟨by omega, ⟨w, n.symm ▸ receipt⟩, lower, upper⟩
  | join _ _ ih₁ ih₂ => exact ih₁.append ih₂

theorem Certified.complete {p : Schedule a b l r} (h : Certified p xs) :
    Fine.Sealed a b (r-l) xs := h.checked.complete

end Direct300
