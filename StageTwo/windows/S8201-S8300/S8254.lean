import Direct300.Schedule

namespace Direct300.S8254

def slice : Slice := ⟨28436369102, 28439659738, 96096332731, 96107976680, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205665 := by decide +kernel

def plan : Schedule 28436369102 28439659738 96096332731 96107976680 :=
  .leaf slice bounds.1

end Direct300.S8254
