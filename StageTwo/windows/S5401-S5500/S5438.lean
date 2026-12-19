import Direct300.Schedule

namespace Direct300.S5438

def slice : Slice := ⟨19091731506, 19095082181, 63306971203, 63318615153, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209418 := by decide +kernel

def plan : Schedule 19091731506 19095082181 63306971203 63318615153 :=
  .leaf slice bounds.1

end Direct300.S5438
