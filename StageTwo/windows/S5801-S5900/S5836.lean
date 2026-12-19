import Direct300.Schedule

namespace Direct300.S5836

def slice : Slice := ⟨20423226862, 20426567224, 67941263067, 67952907015, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208773 := by decide +kernel

def plan : Schedule 20423226862 20426567224 67941263067 67952907015 :=
  .leaf slice bounds.1

end Direct300.S5836
