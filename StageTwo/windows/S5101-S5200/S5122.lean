import Direct300.Schedule

namespace Direct300.S5122

def slice : Slice := ⟨18031540076, 18034899541, 59627483189, 59639127139, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209967 := by decide +kernel

def plan : Schedule 18031540076 18034899541 59627483189 59639127139 :=
  .leaf slice bounds.1

end Direct300.S5122
