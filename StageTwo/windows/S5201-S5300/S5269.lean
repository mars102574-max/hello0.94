import Direct300.Schedule

namespace Direct300.S5269

def slice : Slice := ⟨18525076136, 18528431441, 61339143753, 61350787704, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209707 := by decide +kernel

def plan : Schedule 18525076136 18528431441 61339143753 61350787704 :=
  .leaf slice bounds.1

end Direct300.S5269
