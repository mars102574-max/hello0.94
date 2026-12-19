import Direct300.Schedule

namespace Direct300.S8985

def slice : Slice := ⟨30837394269, 30840672952, 104608059744, 104619703693, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204918 := by decide +kernel

def plan : Schedule 30837394269 30840672952 104608059744 104619703693 :=
  .leaf slice bounds.1

end Direct300.S8985
