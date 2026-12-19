import Direct300.Schedule

namespace Direct300.S5357

def slice : Slice := ⟨18820236902, 18823589776, 62363811302, 62375455250, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209555 := by decide +kernel

def plan : Schedule 18820236902 18823589776 62363811302 62375455250 :=
  .leaf slice bounds.1

end Direct300.S5357
