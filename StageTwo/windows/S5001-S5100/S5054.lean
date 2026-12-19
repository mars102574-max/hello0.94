import Direct300.Schedule

namespace Direct300.S5054

def slice : Slice := ⟨17803028733, 17806390166, 58835694631, 58847338580, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210090 := by decide +kernel

def plan : Schedule 17803028733 17806390166 58835694631 58847338580 :=
  .leaf slice bounds.1

end Direct300.S5054
