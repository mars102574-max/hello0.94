import Direct300.Schedule

namespace Direct300.S6551

def slice : Slice := ⟨22805484319, 22808807940, 76266686891, 76278330839, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207727 := by decide +kernel

def plan : Schedule 22805484319 22808807940 76266686891 76278330839 :=
  .leaf slice bounds.1

end Direct300.S6551
