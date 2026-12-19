import Direct300.Schedule

namespace Direct300.S2630

def slice : Slice := ⟨9548394608, 9551855395, 30608915771, 30620560782, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216300 := by decide +kernel

def plan : Schedule 9548394608 9551855395 30608915771 30620560782 :=
  .leaf slice bounds.1

end Direct300.S2630
