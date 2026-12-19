import Direct300.Schedule

namespace Direct300.S1496

def slice : Slice := ⟨5577850758, 5581401814, 17403475078, 17415120091, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 221941 := by decide +kernel

def plan : Schedule 5577850758 5581401814 17403475078 17415120091 :=
  .leaf slice bounds.1

end Direct300.S1496
