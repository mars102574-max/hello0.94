import Direct300.Schedule

namespace Direct300.S1518

def slice : Slice := ⟨5655948765, 5659497426, 17659665288, 17671310298, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221792 := by decide +kernel

def plan : Schedule 5655948765 5659497426 17659665288 17671310298 :=
  .leaf slice bounds.1

end Direct300.S1518
