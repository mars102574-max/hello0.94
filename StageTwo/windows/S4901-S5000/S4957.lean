import Direct300.Schedule

namespace Direct300.S4957

def slice : Slice := ⟨17476830163, 17480194454, 57706231540, 57717875488, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210269 := by decide +kernel

def plan : Schedule 17476830163 17480194454 57706231540 57717875488 :=
  .leaf slice bounds.1

end Direct300.S4957
