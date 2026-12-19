import Direct300.Schedule

namespace Direct300.S5951

def slice : Slice := ⟨20807206165, 20810543689, 69280317247, 69291961196, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208596 := by decide +kernel

def plan : Schedule 20807206165 20810543689 69280317247 69291961196 :=
  .leaf slice bounds.1

end Direct300.S5951
