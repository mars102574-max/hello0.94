import Direct300.Schedule

namespace Direct300.S9290

def slice : Slice := ⟨31836677121, 31839951125, 108159464316, 108171108264, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204626 := by decide +kernel

def plan : Schedule 31836677121 31839951125 108159464316 108171108264 :=
  .leaf slice bounds.1

end Direct300.S9290
