import Direct300.Schedule

namespace Direct300.S6879

def slice : Slice := ⟨23894472944, 23897789538, 80085902297, 80097546247, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207288 := by decide +kernel

def plan : Schedule 23894472944 23897789538 80085902297 80097546247 :=
  .leaf slice bounds.1

end Direct300.S6879
