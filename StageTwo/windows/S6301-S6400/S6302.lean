import Direct300.Schedule

namespace Direct300.S6302

def slice : Slice := ⟨21977208124, 21980537340, 73367343490, 73378987439, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208076 := by decide +kernel

def plan : Schedule 21977208124 21980537340 73367343490 73378987439 :=
  .leaf slice bounds.1

end Direct300.S6302
