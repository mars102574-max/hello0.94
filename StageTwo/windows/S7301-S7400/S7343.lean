import Direct300.Schedule

namespace Direct300.S7343

def slice : Slice := ⟨25431183725, 25434490975, 85488694822, 85500338772, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206704 := by decide +kernel

def plan : Schedule 25431183725 25434490975 85488694822 85500338772 :=
  .leaf slice bounds.1

end Direct300.S7343
