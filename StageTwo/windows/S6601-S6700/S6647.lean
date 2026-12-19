import Direct300.Schedule

namespace Direct300.S6647

def slice : Slice := ⟨23124452163, 23127773689, 77384506033, 77396149983, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207596 := by decide +kernel

def plan : Schedule 23124452163 23127773689 77384506033 77396149983 :=
  .leaf slice bounds.1

end Direct300.S6647
