import Psi094.Final.Prefix
import Psi094.Final.Debit
import Psi094.Omit.Offset
import Psi094.Tail.RightClosed

namespace Psi094.Final
open Buthe Buthe.StageTwo Buthe.Opt.Stage3ExplicitFormula
open Buthe.Opt.OneShotZeroBracket Buthe.StageTwo.Opt Buthe.Opt.OSFFTWithOAIRH
open Psi094.Shard
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure Ready (H n : ℕ) (xs : List ZeroBox) : Prop where
  valid : ValidWideZeroList 0 H xs
  count : (Tail.positive H).card = n

variable {H n : ℕ} {xs : List ZeroBox} {rows : Psi094.Shard.Data}

/-- The cumulative count includes the 17,905 zeros below the first Direct300 window. -/
theorem Initial.extend (h : Initial xs) (c : Direct300.Checked 16384 H 17905 n rows) :
    Ready H n (table xs rows) := by
  obtain ⟨_, sheet⟩ := c.body
  have hsealed := c.complete
  constructor
  · refine validWideZeroList_append (by decide) sheet.order h.valid hsealed.1 h.upper ?_
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    have g := (Omit.geometry ((inside_check _ _ _).symm.trans sheet.separated)).2 p hp
    have hd : (0:ℚ) < Direct300.Fine.den := by norm_num [Direct300.Fine.den]
    exact (lt_div_iff₀ hd).mpr (by exact_mod_cast g.1)
  · rw [Tail.positive_count, hsealed.extend sheet.order h.count, Nat.add_sub_of_le c.monotone]

theorem Ready.bounded (v : Ready H n xs) (hh : 200 ≤ H) :
    Omit.Bounded H H xs (debit H n xs:ℝ) := by
  apply Omit.full le_rfl (by exact_mod_cast hh) v.valid
  rw [v.count]
  exact debit_bound H n xs

end Psi094.Final
