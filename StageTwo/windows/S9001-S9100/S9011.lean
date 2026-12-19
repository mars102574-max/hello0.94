import Direct300.Schedule

namespace Direct300.S9011

def slice : Slice := ⟨30922634958, 30925913236, 104910802429, 104922446381, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204893 := by decide +kernel

def plan : Schedule 30922634958 30925913236 104910802429 104922446381 :=
  .leaf slice bounds.1

end Direct300.S9011
