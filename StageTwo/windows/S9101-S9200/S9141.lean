import Direct300.Schedule

namespace Direct300.S9141

def slice : Slice := ⟨31348681140, 31351957409, 106424515852, 106436159802, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204767 := by decide +kernel

def plan : Schedule 31348681140 31351957409 106424515852 106436159802 :=
  .leaf slice bounds.1

end Direct300.S9141
