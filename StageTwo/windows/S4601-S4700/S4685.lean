import Direct300.Schedule

namespace Direct300.S4685

def slice : Slice := ⟨16560614697, 16563987339, 54539077301, 54550721252, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210791 := by decide +kernel

def plan : Schedule 16560614697 16563987339 54539077301 54550721252 :=
  .leaf slice bounds.1

end Direct300.S4685
