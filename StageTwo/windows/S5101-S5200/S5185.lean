import Direct300.Schedule

namespace Direct300.S5185

def slice : Slice := ⟨18243130470, 18246488136, 60361052004, 60372695952, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209855 := by decide +kernel

def plan : Schedule 18243130470 18246488136 60361052004 60372695952 :=
  .leaf slice bounds.1

end Direct300.S5185
