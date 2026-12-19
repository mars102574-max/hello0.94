import Direct300.Schedule

namespace Direct300.S7271

def slice : Slice := ⟨25193010473, 25196319130, 84650330462, 84661974412, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206792 := by decide +kernel

def plan : Schedule 25193010473 25196319130 84650330462 84661974412 :=
  .leaf slice bounds.1

end Direct300.S7271
