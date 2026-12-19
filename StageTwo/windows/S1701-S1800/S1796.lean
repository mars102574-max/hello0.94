import Direct300.Schedule

namespace Direct300.S1796

def slice : Slice := ⟨6638572540, 6642093852, 20896977908, 20908622919, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220082 := by decide +kernel

def plan : Schedule 6638572540 6642093852 20896977908 20908622919 :=
  .leaf slice bounds.1

end Direct300.S1796
