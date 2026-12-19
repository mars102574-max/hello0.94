import Direct300.Schedule

namespace Direct300.S5008

def slice : Slice := ⟨17648371188, 17651733969, 58300072959, 58311716908, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210174 := by decide +kernel

def plan : Schedule 17648371188 17651733969 58300072959 58311716908 :=
  .leaf slice bounds.1

end Direct300.S5008
