import Direct300.Schedule

namespace Direct300.S1297

def slice : Slice := ⟨4868894169, 4872468799, 15086118203, 15097763212, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223415 := by decide +kernel

def plan : Schedule 4868894169 4872468799 15086118203 15097763212 :=
  .leaf slice bounds.1

end Direct300.S1297
