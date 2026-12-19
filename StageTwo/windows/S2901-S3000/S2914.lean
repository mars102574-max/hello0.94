import Direct300.Schedule

namespace Direct300.S2914

def slice : Slice := ⟨10528962475, 10532407336, 33916098449, 33927743458, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215304 := by decide +kernel

def plan : Schedule 10528962475 10532407336 33916098449 33927743458 :=
  .leaf slice bounds.1

end Direct300.S2914
