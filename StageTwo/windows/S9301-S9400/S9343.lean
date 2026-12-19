import Direct300.Schedule

namespace Direct300.S9343

def slice : Slice := ⟨32010178624, 32013451833, 108776593631, 108788237582, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204576 := by decide +kernel

def plan : Schedule 32010178624 32013451833 108776593631 108788237582 :=
  .leaf slice bounds.1

end Direct300.S9343
