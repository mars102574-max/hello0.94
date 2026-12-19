import Direct300.Schedule

namespace Direct300.S8097

def slice : Slice := ⟨27919525345, 27922818698, 94268232672, 94279876623, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205835 := by decide +kernel

def plan : Schedule 27919525345 27922818698 94268232672 94279876623 :=
  .leaf slice bounds.1

end Direct300.S8097
