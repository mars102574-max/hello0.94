import Direct300.Schedule

namespace Direct300.S1641

def slice : Slice := ⟨6091646929, 6095182868, 19092001446, 19103646458, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220997 := by decide +kernel

def plan : Schedule 6091646929 6095182868 19092001446 19103646458 :=
  .leaf slice bounds.1

end Direct300.S1641
