import Direct300.Schedule

namespace Direct300.S8606

def slice : Slice := ⟨29593630936, 29596915679, 100195002919, 100206646869, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205297 := by decide +kernel

def plan : Schedule 29593630936 29596915679 100195002919 100206646869 :=
  .leaf slice bounds.1

end Direct300.S8606
