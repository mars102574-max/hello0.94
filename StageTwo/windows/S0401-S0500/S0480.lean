import Direct300.Schedule

namespace Direct300.S0480

def slice : Slice := ⟨1893217101, 1896960359, 5581455925, 5593087895, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233954 := by decide +kernel

def plan : Schedule 1893217101 1896960359 5581455925 5593087895 :=
  .leaf slice bounds.1

end Direct300.S0480
