import Direct300.Schedule

namespace Direct300.S9010

def slice : Slice := ⟨30919356665, 30922634958, 104899158481, 104910802429, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204894 := by decide +kernel

def plan : Schedule 30919356665 30922634958 104899158481 104910802429 :=
  .leaf slice bounds.1

end Direct300.S9010
