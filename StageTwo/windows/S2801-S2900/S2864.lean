import Direct300.Schedule

namespace Direct300.S2864

def slice : Slice := ⟨10356651350, 10360098889, 33333847976, 33345492987, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215472 := by decide +kernel

def plan : Schedule 10356651350 10360098889 33333847976 33345492987 :=
  .leaf slice bounds.1

end Direct300.S2864
