import Direct300.Schedule

namespace Direct300.S5764

def slice : Slice := ⟨20182654938, 20185997108, 67102898709, 67114542657, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208886 := by decide +kernel

def plan : Schedule 20182654938 20185997108 67102898709 67114542657 :=
  .leaf slice bounds.1

end Direct300.S5764
