import Direct300.Schedule

namespace Direct300.S8272

def slice : Slice := ⟨28495597932, 28498888261, 96305923817, 96317567770, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205646 := by decide +kernel

def plan : Schedule 28495597932 28498888261 96305923817 96317567770 :=
  .leaf slice bounds.1

end Direct300.S8272
