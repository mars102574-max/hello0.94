import Direct300.Schedule

namespace Direct300.S7390

def slice : Slice := ⟨25586603491, 25589909830, 86035960442, 86047604391, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206647 := by decide +kernel

def plan : Schedule 25586603491 25589909830 86035960442 86047604391 :=
  .leaf slice bounds.1

end Direct300.S7390
