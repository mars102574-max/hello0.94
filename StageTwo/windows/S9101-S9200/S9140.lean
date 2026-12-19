import Direct300.Schedule

namespace Direct300.S9140

def slice : Slice := ⟨31345404856, 31348681140, 106412871903, 106424515852, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204768 := by decide +kernel

def plan : Schedule 31345404856 31348681140 106412871903 106424515852 :=
  .leaf slice bounds.1

end Direct300.S9140
