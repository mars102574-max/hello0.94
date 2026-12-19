import Direct300.Schedule

namespace Direct300.S2814

def slice : Slice := ⟨10184205029, 10187655297, 32751597505, 32763242515, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215642 := by decide +kernel

def plan : Schedule 10184205029 10187655297 32751597505 32763242515 :=
  .leaf slice bounds.1

end Direct300.S2814
