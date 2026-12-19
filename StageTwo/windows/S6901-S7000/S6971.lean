import Direct300.Schedule

namespace Direct300.S6971

def slice : Slice := ⟨24199512639, 24202827327, 81157145642, 81168789593, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207168 := by decide +kernel

def plan : Schedule 24199512639 24202827327 81157145642 81168789593 :=
  .leaf slice bounds.1

end Direct300.S6971
