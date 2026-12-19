import Direct300.Schedule

namespace Direct300.S5934

def slice : Slice := ⟨20750464516, 20753802456, 69082370109, 69094014058, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208622 := by decide +kernel

def plan : Schedule 20750464516 20753802456 69082370109 69094014058 :=
  .leaf slice bounds.1

end Direct300.S5934
