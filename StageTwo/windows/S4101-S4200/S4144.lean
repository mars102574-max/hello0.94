import Direct300.Schedule

namespace Direct300.S4144

def slice : Slice := ⟨14731096894, 14734488142, 48239460047, 48251105057, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211953 := by decide +kernel

def plan : Schedule 14731096894 14734488142 48239460047 48251105057 :=
  .leaf slice bounds.1

end Direct300.S4144
