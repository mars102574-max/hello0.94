import Direct300.Schedule

namespace Direct300.S9248

def slice : Slice := ⟨31699155316, 31702429955, 107670418438, 107682062389, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204665 := by decide +kernel

def plan : Schedule 31699155316 31702429955 107670418438 107682062389 :=
  .leaf slice bounds.1

end Direct300.S9248
