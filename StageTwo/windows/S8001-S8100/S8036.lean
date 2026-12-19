import Direct300.Schedule

namespace Direct300.S8036

def slice : Slice := ⟨27718597656, 27721892080, 93557951758, 93569595708, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205902 := by decide +kernel

def plan : Schedule 27718597656 27721892080 93557951758 93569595708 :=
  .leaf slice bounds.1

end Direct300.S8036
