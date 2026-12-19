import Direct300.Schedule

namespace Direct300.S1739

def slice : Slice := ⟨6437707471, 6441233995, 20233212372, 20244857379, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220408 := by decide +kernel

def plan : Schedule 6437707471 6441233995 20233212372 20244857379 :=
  .leaf slice bounds.1

end Direct300.S1739
