import Direct300.Schedule

namespace Direct300.S8122

def slice : Slice := ⟨28001853929, 28005146845, 94559331409, 94570975357, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205808 := by decide +kernel

def plan : Schedule 28001853929 28005146845 94559331409 94570975357 :=
  .leaf slice bounds.1

end Direct300.S8122
