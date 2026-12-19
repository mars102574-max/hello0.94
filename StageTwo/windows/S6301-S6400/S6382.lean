import Direct300.Schedule

namespace Direct300.S6382

def slice : Slice := ⟨22243473232, 22246800625, 74298859441, 74310503391, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207963 := by decide +kernel

def plan : Schedule 22243473232 22246800625 74298859441 74310503391 :=
  .leaf slice bounds.1

end Direct300.S6382
