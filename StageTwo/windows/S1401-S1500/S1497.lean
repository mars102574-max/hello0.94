import Direct300.Schedule

namespace Direct300.S1497

def slice : Slice := ⟨5581401814, 5584952759, 17415120091, 17426765100, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221935 := by decide +kernel

def plan : Schedule 5581401814 5584952759 17415120091 17426765100 :=
  .leaf slice bounds.1

end Direct300.S1497
