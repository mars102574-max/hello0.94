import Direct300.Schedule

namespace Direct300.S8605

def slice : Slice := ⟨29590346177, 29593630936, 100183358971, 100195002919, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205298 := by decide +kernel

def plan : Schedule 29590346177 29593630936 100183358971 100195002919 :=
  .leaf slice bounds.1

end Direct300.S8605
