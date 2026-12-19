import Direct300.Schedule

namespace Direct300.S6000

def slice : Slice := ⟨20970716211, 20974052544, 69850870770, 69862514719, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208521 := by decide +kernel

def plan : Schedule 20970716211 20974052544 69850870770 69862514719 :=
  .leaf slice bounds.1

end Direct300.S6000
