import Direct300.Schedule

namespace Direct300.S5937

def slice : Slice := ⟨20760478262, 20763816128, 69117301956, 69128945904, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208617 := by decide +kernel

def plan : Schedule 20760478262 20763816128 69117301956 69128945904 :=
  .leaf slice bounds.1

end Direct300.S5937
