import Direct300.Schedule

namespace Direct300.S5395

def slice : Slice := ⟨18947626928, 18950978766, 62806281379, 62817925329, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209490 := by decide +kernel

def plan : Schedule 18947626928 18950978766 62806281379 62817925329 :=
  .leaf slice bounds.1

end Direct300.S5395
