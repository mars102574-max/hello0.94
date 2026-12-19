import Direct300.Schedule

namespace Direct300.S6489

def slice : Slice := ⟨22599376672, 22602701664, 75544762028, 75556405976, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207812 := by decide +kernel

def plan : Schedule 22599376672 22602701664 75544762028 75556405976 :=
  .leaf slice bounds.1

end Direct300.S6489
