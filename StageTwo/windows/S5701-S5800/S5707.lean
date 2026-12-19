import Direct300.Schedule

namespace Direct300.S5707

def slice : Slice := ⟨19992109296, 19995452915, 66439193591, 66450837541, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208977 := by decide +kernel

def plan : Schedule 19992109296 19995452915 66439193591 66450837541 :=
  .leaf slice bounds.1

end Direct300.S5707
