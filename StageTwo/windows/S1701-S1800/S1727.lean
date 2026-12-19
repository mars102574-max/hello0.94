import Direct300.Schedule

namespace Direct300.S1727

def slice : Slice := ⟨6395381895, 6398909541, 20093472256, 20105117268, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220478 := by decide +kernel

def plan : Schedule 6395381895 6398909541 20093472256 20105117268 :=
  .leaf slice bounds.1

end Direct300.S1727
