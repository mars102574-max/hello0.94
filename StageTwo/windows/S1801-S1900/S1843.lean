import Direct300.Schedule

namespace Direct300.S1843

def slice : Slice := ⟨6803977940, 6807495087, 21444293353, 21455938362, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219822 := by decide +kernel

def plan : Schedule 6803977940 6807495087 21444293353 21455938362 :=
  .leaf slice bounds.1

end Direct300.S1843
