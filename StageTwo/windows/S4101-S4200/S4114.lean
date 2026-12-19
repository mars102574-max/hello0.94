import Direct300.Schedule

namespace Direct300.S4114

def slice : Slice := ⟨14629342583, 14632734921, 47890109764, 47901754774, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212022 := by decide +kernel

def plan : Schedule 14629342583 14632734921 47890109764 47901754774 :=
  .leaf slice bounds.1

end Direct300.S4114
