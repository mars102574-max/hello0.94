import Direct300.Schedule

namespace Direct300.S4863

def slice : Slice := ⟨17160452901, 17163820020, 56611700294, 56623344242, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210445 := by decide +kernel

def plan : Schedule 17160452901 17163820020 56611700294 56623344242 :=
  .leaf slice bounds.1

end Direct300.S4863
