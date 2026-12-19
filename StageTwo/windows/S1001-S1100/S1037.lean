import Direct300.Schedule

namespace Direct300.S1037

def slice : Slice := ⟨3935420620, 3939028751, 12060463004, 12072094972, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225509 := by decide +kernel

def plan : Schedule 3935420620 3939028751 12060463004 12072094972 :=
  .leaf slice bounds.1

end Direct300.S1037
