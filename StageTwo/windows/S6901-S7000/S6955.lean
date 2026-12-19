import Direct300.Schedule

namespace Direct300.S6955

def slice : Slice := ⟨24146474834, 24149789852, 80970842449, 80982486402, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207189 := by decide +kernel

def plan : Schedule 24146474834 24149789852 80970842449 80982486402 :=
  .leaf slice bounds.1

end Direct300.S6955
