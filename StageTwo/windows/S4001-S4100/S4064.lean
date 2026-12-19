import Direct300.Schedule

namespace Direct300.S4064

def slice : Slice := ⟨14459678992, 14463073165, 47307859294, 47319504303, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212136 := by decide +kernel

def plan : Schedule 14459678992 14463073165 47307859294 47319504303 :=
  .leaf slice bounds.1

end Direct300.S4064
