import Direct300.Schedule

namespace Direct300.S8814

def slice : Slice := ⟨30276508134, 30279789516, 102616944397, 102628588345, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205087 := by decide +kernel

def plan : Schedule 30276508134 30279789516 102616944397 102628588345 :=
  .leaf slice bounds.1

end Direct300.S8814
