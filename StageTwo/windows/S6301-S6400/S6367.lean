import Direct300.Schedule

namespace Direct300.S6367

def slice : Slice := ⟨22193559620, 22196887353, 74124200200, 74135844150, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207984 := by decide +kernel

def plan : Schedule 22193559620 22196887353 74124200200 74135844150 :=
  .leaf slice bounds.1

end Direct300.S6367
