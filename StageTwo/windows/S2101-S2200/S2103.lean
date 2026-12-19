import Direct300.Schedule

namespace Direct300.S2103

def slice : Slice := ⟨7715634570, 7719130591, 24471995803, 24483640812, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218502 := by decide +kernel

def plan : Schedule 7715634570 7719130591 24471995803 24483640812 :=
  .leaf slice bounds.1

end Direct300.S2103
