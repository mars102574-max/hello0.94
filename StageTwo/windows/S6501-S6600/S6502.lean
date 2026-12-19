import Direct300.Schedule

namespace Direct300.S6502

def slice : Slice := ⟨22642599843, 22645924547, 75696133370, 75707777319, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207794 := by decide +kernel

def plan : Schedule 22642599843 22645924547 75696133370 75707777319 :=
  .leaf slice bounds.1

end Direct300.S6502
