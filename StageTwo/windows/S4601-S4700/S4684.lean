import Direct300.Schedule

namespace Direct300.S4684

def slice : Slice := ⟨16557242023, 16560614697, 54527433349, 54539077301, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210793 := by decide +kernel

def plan : Schedule 16557242023 16560614697 54527433349 54539077301 :=
  .leaf slice bounds.1

end Direct300.S4684
