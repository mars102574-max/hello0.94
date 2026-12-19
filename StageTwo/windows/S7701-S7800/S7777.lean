import Direct300.Schedule

namespace Direct300.S7777

def slice : Slice := ⟨26864741177, 26868040249, 90542168864, 90553812814, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206192 := by decide +kernel

def plan : Schedule 26864741177 26868040249 90542168864 90553812814 :=
  .leaf slice bounds.1

end Direct300.S7777
