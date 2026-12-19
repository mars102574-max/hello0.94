import Direct300.Schedule

namespace Direct300.S1149

def slice : Slice := ⟨4338554220, 4342145071, 13363243600, 13374875570, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224429 := by decide +kernel

def plan : Schedule 4338554220 4342145071 13363243600 13374875570 :=
  .leaf slice bounds.1

end Direct300.S1149
