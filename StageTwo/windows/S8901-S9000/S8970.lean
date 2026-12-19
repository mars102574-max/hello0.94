import Direct300.Schedule

namespace Direct300.S8970

def slice : Slice := ⟨30788212147, 30791491065, 104433400503, 104445044454, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204933 := by decide +kernel

def plan : Schedule 30788212147 30791491065 104433400503 104445044454 :=
  .leaf slice bounds.1

end Direct300.S8970
