import Direct300.Schedule

namespace Direct300.S7247

def slice : Slice := ⟨25113596805, 25116905934, 84370875679, 84382519627, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206821 := by decide +kernel

def plan : Schedule 25113596805 25116905934 84370875679 84382519627 :=
  .leaf slice bounds.1

end Direct300.S7247
