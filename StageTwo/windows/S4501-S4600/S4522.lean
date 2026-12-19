import Direct300.Schedule

namespace Direct300.S4522

def slice : Slice := ⟨16010445476, 16013823379, 52641113546, 52652757498, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211119 := by decide +kernel

def plan : Schedule 16010445476 16013823379 52641113546 52652757498 :=
  .leaf slice bounds.1

end Direct300.S4522
