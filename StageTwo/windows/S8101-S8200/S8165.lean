import Direct300.Schedule

namespace Direct300.S8165

def slice : Slice := ⟨28143433632, 28146725801, 95060021235, 95071665182, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205761 := by decide +kernel

def plan : Schedule 28143433632 28146725801 95060021235 95071665182 :=
  .leaf slice bounds.1

end Direct300.S8165
