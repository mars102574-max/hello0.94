import Direct300.Schedule

namespace Direct300.S4424

def slice : Slice := ⟨15679250179, 15682631344, 51500006506, 51511650456, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211323 := by decide +kernel

def plan : Schedule 15679250179 15682631344 51500006506 51511650456 :=
  .leaf slice bounds.1

end Direct300.S4424
