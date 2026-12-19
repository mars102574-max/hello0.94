import Direct300.Schedule

namespace Direct300.S0104

def slice : Slice := ⟨441688999, 445845571, 1199845820, 1211801768, 11955948⟩

theorem bounds : slice.Valid ∧ slice.pages = 259786 := by decide +kernel

def plan : Schedule 441688999 445845571 1199845820 1211801768 :=
  .leaf slice bounds.1

end Direct300.S0104
