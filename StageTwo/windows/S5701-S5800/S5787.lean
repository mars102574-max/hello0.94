import Direct300.Schedule

namespace Direct300.S5787

def slice : Slice := ⟨20259518465, 20262860055, 67370709545, 67382353493, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208850 := by decide +kernel

def plan : Schedule 20259518465 20262860055 67370709545 67382353493 :=
  .leaf slice bounds.1

end Direct300.S5787
