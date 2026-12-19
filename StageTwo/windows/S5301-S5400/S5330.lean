import Direct300.Schedule

namespace Direct300.S5330

def slice : Slice := ⟨18729698932, 18733052548, 62049424665, 62061068618, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209601 := by decide +kernel

def plan : Schedule 18729698932 18733052548 62049424665 62061068618 :=
  .leaf slice bounds.1

end Direct300.S5330
