import Direct300.Schedule

namespace Direct300.S6595

def slice : Slice := ⟨22951702895, 22955025552, 76779020665, 76790664615, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207667 := by decide +kernel

def plan : Schedule 22951702895 22955025552 76779020665 76790664615 :=
  .leaf slice bounds.1

end Direct300.S6595
