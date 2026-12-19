import Direct300.Schedule

namespace Direct300.S5035

def slice : Slice := ⟨17739155957, 17742517946, 58614459590, 58626103543, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 210125 := by decide +kernel

def plan : Schedule 17739155957 17742517946 58614459590 58626103543 :=
  .leaf slice bounds.1

end Direct300.S5035
