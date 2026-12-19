import Direct300.Schedule

namespace Direct300.S5356

def slice : Slice := ⟨18816884000, 18820236902, 62352167350, 62363811302, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209557 := by decide +kernel

def plan : Schedule 18816884000 18820236902 62352167350 62363811302 :=
  .leaf slice bounds.1

end Direct300.S5356
