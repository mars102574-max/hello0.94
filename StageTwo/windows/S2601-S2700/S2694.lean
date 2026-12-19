import Direct300.Schedule

namespace Direct300.S2694

def slice : Slice := ⟨9769766395, 9773223434, 31354196376, 31365841384, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216065 := by decide +kernel

def plan : Schedule 9769766395 9773223434 31354196376 31365841384 :=
  .leaf slice bounds.1

end Direct300.S2694
