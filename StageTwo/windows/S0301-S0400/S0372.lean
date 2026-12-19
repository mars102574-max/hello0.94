import Direct300.Schedule

namespace Direct300.S0372

def slice : Slice := ⟨1486230533, 1490029940, 4324354306, 4336014573, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 237463 := by decide +kernel

def plan : Schedule 1486230533 1490029940 4324354306 4336014573 :=
  .leaf slice bounds.1

end Direct300.S0372
