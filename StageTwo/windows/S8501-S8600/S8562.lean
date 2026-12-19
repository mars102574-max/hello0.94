import Direct300.Schedule

namespace Direct300.S8562

def slice : Slice := ⟨29449086010, 29452371475, 99682669147, 99694313095, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205342 := by decide +kernel

def plan : Schedule 29449086010 29452371475 99682669147 99694313095 :=
  .leaf slice bounds.1

end Direct300.S8562
