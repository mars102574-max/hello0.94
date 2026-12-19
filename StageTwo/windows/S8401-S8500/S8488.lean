import Direct300.Schedule

namespace Direct300.S8488

def slice : Slice := ⟨29205915767, 29209202456, 98821016891, 98832660841, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205419 := by decide +kernel

def plan : Schedule 29205915767 29209202456 98821016891 98832660841 :=
  .leaf slice bounds.1

end Direct300.S8488
