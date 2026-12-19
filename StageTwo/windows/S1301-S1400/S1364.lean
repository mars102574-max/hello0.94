import Direct300.Schedule

namespace Direct300.S1364

def slice : Slice := ⟨5108116144, 5111682421, 15866333835, 15877978847, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222893 := by decide +kernel

def plan : Schedule 5108116144 5111682421 15866333835 15877978847 :=
  .leaf slice bounds.1

end Direct300.S1364
