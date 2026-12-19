import Direct300.Schedule

namespace Direct300.S6933

def slice : Slice := ⟨24073539231, 24076854703, 80714675565, 80726319515, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207217 := by decide +kernel

def plan : Schedule 24073539231 24076854703 80714675565 80726319515 :=
  .leaf slice bounds.1

end Direct300.S6933
