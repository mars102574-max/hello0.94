import Direct300.Schedule

namespace Direct300.S2834

def slice : Slice := ⟨10253199947, 10256649117, 32984497697, 32996142706, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215574 := by decide +kernel

def plan : Schedule 10253199947 10256649117 32984497697 32996142706 :=
  .leaf slice bounds.1

end Direct300.S2834
