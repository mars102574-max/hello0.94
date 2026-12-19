import Direct300.Schedule

namespace Direct300.S0734

def slice : Slice := ⟨2833687936, 2837355500, 8535976209, 8547608177, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229223 := by decide +kernel

def plan : Schedule 2833687936 2837355500 8535976209 8547608177 :=
  .leaf slice bounds.1

end Direct300.S0734
