import Buthe.StageOne

namespace Hello094.ScanAssembly
open PsiSlice Buthe.StageOne

/-- Concatenate two successful scans. The right scan starts at the state
    produced by the left scan, and the shared integer is visited only once. -/
theorem append {a left right : Nat} {input middle output : Interval}
    (hl : scan a input left = (true, middle))
    (hr : scan (a + left) middle right = (true, output)) :
    scan a input (left + right) = (true, output) := by
  induction left generalizing a input with
  | zero =>
    have eq : input = middle := congrArg Prod.snd hl
    cases eq
    rw [Nat.zero_add]
    exact hr
  | succ k ih =>
    let step := if primePowerBase a == 0 then input else input.add (logNat (primePowerBase a))
    rw [Nat.succ_add]
    change (if endpointsOK step a (10^7) then scan (a+1) step k else (false, step)) = _ at hl
    change (if endpointsOK step a (10^7) then scan (a+1) step (k+right) else (false, step)) = _
    cases flag : endpointsOK step a (10^7) with
    | false =>
      rw [flag] at hl
      cases hl
    | true =>
      rw [flag] at hl
      apply ih hl
      rw [Nat.succ_add]
      exact hr

/-- The equalities are closed numeral equalities in a generated parent. -/
theorem join (a b c : Nat) {input middle output : Interval}
    (aligned : a + (b - a) = b) (length : (b - a) + (c - b) = c - a)
    (left : Goal a b input middle) (right : Goal b c middle output) :
    Goal a c input output := by
  change scan a input (c - a) = (true, output)
  rw [← length]
  apply append left
  rw [aligned]
  exact right

/-- A scan starting at the actual prefix certifies every integer endpoint. -/
theorem fromPrefix {start len : Nat} {outgoing : Interval}
    (ok : scan (start + 1) (prefixSum start) len = (true, outgoing)) :
    prefixSum (start + len) = outgoing ∧
    ∀ n, start < n → n ≤ start + len →
      endpointsOK (prefixSum n) n (10^7) = true := by
  induction len generalizing start with
  | zero =>
    exact ⟨congrArg Prod.snd ok, fun _ hn hu => False.elim (Nat.not_le_of_gt hn hu)⟩
  | succ k ih =>
    change (if endpointsOK (prefixSum (start+1)) (start+1) (10^7) then
      scan (start+1+1) (prefixSum (start+1)) k else _) = (true, outgoing) at ok
    cases flag : endpointsOK (prefixSum (start+1)) (start+1) (10^7) with
    | false =>
      rw [flag] at ok
      cases ok
    | true =>
      rw [flag] at ok
      obtain ⟨hend, hrest⟩ := ih ok
      have edge : start + (k + 1) = (start+1) + k := (Nat.succ_add start k).symm
      rw [edge]
      refine ⟨hend, ?_⟩
      intro n hn hlast
      cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with
      | inl he => cases he; exact flag
      | inr hlt => exact hrest n hlt hlast

end Hello094.ScanAssembly

#print axioms Hello094.ScanAssembly.join
#print axioms Hello094.ScanAssembly.fromPrefix
