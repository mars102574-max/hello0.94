import Direct300.Schedule

namespace Direct300.S4183

def slice : Slice := ⟨14863328848, 14866718692, 48693615415, 48705260425, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211866 := by decide +kernel

def plan : Schedule 14863328848 14866718692 48693615415 48705260425 :=
  .leaf slice bounds.1

end Direct300.S4183
