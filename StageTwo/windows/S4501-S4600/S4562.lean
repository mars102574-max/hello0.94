import Direct300.Schedule

namespace Direct300.S4562

def slice : Slice := ⟨16145535984, 16148912577, 53106871522, 53118515473, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211038 := by decide +kernel

def plan : Schedule 16145535984 16148912577 53106871522 53118515473 :=
  .leaf slice bounds.1

end Direct300.S4562
