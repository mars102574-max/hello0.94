import Direct300.Schedule

namespace Direct300.S4936

def slice : Slice := ⟨17406173157, 17409538075, 57461708600, 57473352550, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210308 := by decide +kernel

def plan : Schedule 17406173157 17409538075 57461708600 57473352550 :=
  .leaf slice bounds.1

end Direct300.S4936
