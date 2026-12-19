import Direct300.Schedule

namespace Direct300.S2631

def slice : Slice := ⟨9551855395, 9555316122, 30620560782, 30632205790, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216296 := by decide +kernel

def plan : Schedule 9551855395 9555316122 30620560782 30632205790 :=
  .leaf slice bounds.1

end Direct300.S2631
