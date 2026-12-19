import Direct300.Schedule

namespace Direct300.S4482

def slice : Slice := ⟨15875302319, 15878681544, 52175355570, 52186999520, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211202 := by decide +kernel

def plan : Schedule 15875302319 15878681544 52175355570 52186999520 :=
  .leaf slice bounds.1

end Direct300.S4482
