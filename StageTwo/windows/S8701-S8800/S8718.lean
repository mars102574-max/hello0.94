import Direct300.Schedule

namespace Direct300.S8718

def slice : Slice := ⟨29961420879, 29964703802, 101499125253, 101510769204, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205183 := by decide +kernel

def plan : Schedule 29961420879 29964703802 101499125253 101510769204 :=
  .leaf slice bounds.1

end Direct300.S8718
