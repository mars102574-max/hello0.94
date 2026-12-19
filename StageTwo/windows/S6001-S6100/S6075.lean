import Direct300.Schedule

namespace Direct300.S6075

def slice : Slice := ⟨21220874306, 21224208835, 70724166976, 70735810923, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208409 := by decide +kernel

def plan : Schedule 21220874306 21224208835 70724166976 70735810923 :=
  .leaf slice bounds.1

end Direct300.S6075
