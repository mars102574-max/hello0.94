import Direct300.Schedule

namespace Direct300.S5618

def slice : Slice := ⟨19694424274, 19697770187, 65402882095, 65414526046, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209120 := by decide +kernel

def plan : Schedule 19694424274 19697770187 65402882095 65414526046 :=
  .leaf slice bounds.1

end Direct300.S5618
