import Direct300.Schedule

namespace Direct300.S5749

def slice : Slice := ⟨20132519348, 20135861898, 66928239466, 66939883416, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208910 := by decide +kernel

def plan : Schedule 20132519348 20135861898 66928239466 66939883416 :=
  .leaf slice bounds.1

end Direct300.S5749
