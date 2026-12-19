import Direct300.Schedule

namespace Direct300.S2595

def slice : Slice := ⟨9427229523, 9430692401, 30201340441, 30212985451, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216430 := by decide +kernel

def plan : Schedule 9427229523 9430692401 30201340441 30212985451 :=
  .leaf slice bounds.1

end Direct300.S2595
