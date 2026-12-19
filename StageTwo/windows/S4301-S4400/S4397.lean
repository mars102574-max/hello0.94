import Direct300.Schedule

namespace Direct300.S4397

def slice : Slice := ⟨15587945956, 15591328034, 51185619872, 51197263821, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211380 := by decide +kernel

def plan : Schedule 15587945956 15591328034 51185619872 51197263821 :=
  .leaf slice bounds.1

end Direct300.S4397
