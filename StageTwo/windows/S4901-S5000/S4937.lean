import Direct300.Schedule

namespace Direct300.S4937

def slice : Slice := ⟨17409538075, 17412902963, 57473352550, 57484996500, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210306 := by decide +kernel

def plan : Schedule 17409538075 17412902963 57473352550 57484996500 :=
  .leaf slice bounds.1

end Direct300.S4937
