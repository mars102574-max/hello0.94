import Direct300.Schedule

namespace Direct300.S2723

def slice : Slice := ⟨9869997170, 9873452543, 31691901649, 31703546657, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215961 := by decide +kernel

def plan : Schedule 9869997170 9873452543 31691901649 31703546657 :=
  .leaf slice bounds.1

end Direct300.S2723
