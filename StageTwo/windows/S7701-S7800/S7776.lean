import Direct300.Schedule

namespace Direct300.S7776

def slice : Slice := ⟨26861442087, 26864741177, 90530524915, 90542168864, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206194 := by decide +kernel

def plan : Schedule 26861442087 26864741177 90530524915 90542168864 :=
  .leaf slice bounds.1

end Direct300.S7776
