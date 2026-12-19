import Direct300.Schedule

namespace Direct300.S8997

def slice : Slice := ⟨30876737436, 30880015932, 104747787138, 104759431088, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204906 := by decide +kernel

def plan : Schedule 30876737436 30880015932 104747787138 104759431088 :=
  .leaf slice bounds.1

end Direct300.S8997
