import Direct300.Schedule

namespace Direct300.S2594

def slice : Slice := ⟨9423766585, 9427229523, 30189695431, 30201340441, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216434 := by decide +kernel

def plan : Schedule 9423766585 9427229523 30189695431 30201340441 :=
  .leaf slice bounds.1

end Direct300.S2594
