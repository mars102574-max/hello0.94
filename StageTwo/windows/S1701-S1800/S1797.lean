import Direct300.Schedule

namespace Direct300.S1797

def slice : Slice := ⟨6642093852, 6645615074, 20908622919, 20920267928, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220077 := by decide +kernel

def plan : Schedule 6642093852 6645615074 20908622919 20920267928 :=
  .leaf slice bounds.1

end Direct300.S1797
