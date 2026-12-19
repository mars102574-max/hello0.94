import Direct300.Schedule

namespace Direct300.S7864

def slice : Slice := ⟨27151692364, 27154989856, 91555192462, 91566836411, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206094 := by decide +kernel

def plan : Schedule 27151692364 27154989856 91555192462 91566836411 :=
  .leaf slice bounds.1

end Direct300.S7864
