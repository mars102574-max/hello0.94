import Direct300.Schedule

namespace Direct300.S8524

def slice : Slice := ⟨29324226116, 29327512209, 99240199067, 99251843019, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205381 := by decide +kernel

def plan : Schedule 29324226116 29327512209 99240199067 99251843019 :=
  .leaf slice bounds.1

end Direct300.S8524
