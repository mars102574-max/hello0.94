import Direct300.Schedule

namespace Direct300.S6966

def slice : Slice := ⟨24182938891, 24186253682, 81098925894, 81110569843, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207175 := by decide +kernel

def plan : Schedule 24182938891 24186253682 81098925894 81110569843 :=
  .leaf slice bounds.1

end Direct300.S6966
