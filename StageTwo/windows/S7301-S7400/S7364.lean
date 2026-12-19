import Direct300.Schedule

namespace Direct300.S7364

def slice : Slice := ⟨25500631889, 25503938731, 85733217757, 85744861706, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206678 := by decide +kernel

def plan : Schedule 25500631889 25503938731 85733217757 85744861706 :=
  .leaf slice bounds.1

end Direct300.S7364
