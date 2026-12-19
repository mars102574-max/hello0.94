import Direct300.Schedule

namespace Direct300.S2587

def slice : Slice := ⟨9399524331, 9402987691, 30108180368, 30119825376, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216460 := by decide +kernel

def plan : Schedule 9399524331 9402987691 30108180368 30119825376 :=
  .leaf slice bounds.1

end Direct300.S2587
