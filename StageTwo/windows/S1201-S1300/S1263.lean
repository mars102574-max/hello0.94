import Direct300.Schedule

namespace Direct300.S1263

def slice : Slice := ⟨4747279741, 4750858792, 14690187884, 14701832894, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223691 := by decide +kernel

def plan : Schedule 4747279741 4750858792 14690187884 14701832894 :=
  .leaf slice bounds.1

end Direct300.S1263
