import Direct300.Schedule

namespace Direct300.S4217

def slice : Slice := ⟨14978563516, 14981952148, 49089545734, 49101190745, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211790 := by decide +kernel

def plan : Schedule 14978563516 14981952148 49089545734 49101190745 :=
  .leaf slice bounds.1

end Direct300.S4217
