import Direct300.Schedule

namespace Direct300.S1681

def slice : Slice := ⟨6233007794, 6236539818, 19557801826, 19569446835, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220752 := by decide +kernel

def plan : Schedule 6233007794 6236539818 19557801826 19569446835 :=
  .leaf slice bounds.1

end Direct300.S1681
