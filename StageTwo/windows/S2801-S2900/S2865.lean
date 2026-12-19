import Direct300.Schedule

namespace Direct300.S2865

def slice : Slice := ⟨10360098889, 10363546374, 33345492987, 33357137997, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215468 := by decide +kernel

def plan : Schedule 10360098889 10363546374 33345492987 33357137997 :=
  .leaf slice bounds.1

end Direct300.S2865
