import Direct300.Schedule

namespace Direct300.S2816

def slice : Slice := ⟨10191105510, 10194555668, 32774887524, 32786532534, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215635 := by decide +kernel

def plan : Schedule 10191105510 10194555668 32774887524 32786532534 :=
  .leaf slice bounds.1

end Direct300.S2816
