import Direct300.Schedule

namespace Direct300.S6077

def slice : Slice := ⟨21227543341, 21230877823, 70747454872, 70759098822, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208406 := by decide +kernel

def plan : Schedule 21227543341 21230877823 70747454872 70759098822 :=
  .leaf slice bounds.1

end Direct300.S6077
