import Direct300.Schedule

namespace Direct300.S4926

def slice : Slice := ⟨17372522330, 17375887548, 57345269106, 57356913057, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210327 := by decide +kernel

def plan : Schedule 17372522330 17375887548 57345269106 57356913057 :=
  .leaf slice bounds.1

end Direct300.S4926
