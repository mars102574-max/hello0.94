import Direct300.Schedule

namespace Direct300.S5279

def slice : Slice := ⟨18558627930, 18561982956, 61455583250, 61467227198, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209690 := by decide +kernel

def plan : Schedule 18558627930 18561982956 61455583250 61467227198 :=
  .leaf slice bounds.1

end Direct300.S5279
