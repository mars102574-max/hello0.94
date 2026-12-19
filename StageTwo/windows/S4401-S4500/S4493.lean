import Direct300.Schedule

namespace Direct300.S4493

def slice : Slice := ⟨15912471965, 15915850825, 52303439014, 52315082964, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211179 := by decide +kernel

def plan : Schedule 15912471965 15915850825 52303439014 52315082964 :=
  .leaf slice bounds.1

end Direct300.S4493
