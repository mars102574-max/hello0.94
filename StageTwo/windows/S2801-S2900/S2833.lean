import Direct300.Schedule

namespace Direct300.S2833

def slice : Slice := ⟨10249750722, 10253199947, 32972852687, 32984497697, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215577 := by decide +kernel

def plan : Schedule 10249750722 10253199947 32972852687 32984497697 :=
  .leaf slice bounds.1

end Direct300.S2833
