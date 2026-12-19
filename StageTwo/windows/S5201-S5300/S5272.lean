import Direct300.Schedule

namespace Direct300.S5272

def slice : Slice := ⟨18535141966, 18538497188, 61374075600, 61385719553, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209702 := by decide +kernel

def plan : Schedule 18535141966 18538497188 61374075600 61385719553 :=
  .leaf slice bounds.1

end Direct300.S5272
