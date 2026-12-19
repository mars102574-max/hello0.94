import Direct300.Schedule

namespace Direct300.S2929

def slice : Slice := ⟨10580629829, 10584073896, 34090773591, 34102418599, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215255 := by decide +kernel

def plan : Schedule 10580629829 10584073896 34090773591 34102418599 :=
  .leaf slice bounds.1

end Direct300.S2929
