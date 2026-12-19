import Direct300.Schedule

namespace Direct300.S5180

def slice : Slice := ⟨18226341714, 18229699522, 60302832258, 60314476207, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209863 := by decide +kernel

def plan : Schedule 18226341714 18229699522 60302832258 60314476207 :=
  .leaf slice bounds.1

end Direct300.S5180
