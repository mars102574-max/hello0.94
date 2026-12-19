import Direct300.Schedule

namespace Direct300.S4531

def slice : Slice := ⟨16040845413, 16044223020, 52745909092, 52757553043, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211101 := by decide +kernel

def plan : Schedule 16040845413 16044223020 52745909092 52757553043 :=
  .leaf slice bounds.1

end Direct300.S4531
