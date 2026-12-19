import Direct300.Schedule

namespace Direct300.S8121

def slice : Slice := ⟨27998560995, 28001853929, 94547687459, 94559331409, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205809 := by decide +kernel

def plan : Schedule 27998560995 28001853929 94547687459 94559331409 :=
  .leaf slice bounds.1

end Direct300.S8121
