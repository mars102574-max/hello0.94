import Direct300.Schedule

namespace Direct300.S9241

def slice : Slice := ⟨31676232422, 31679507167, 107588910792, 107600554742, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204672 := by decide +kernel

def plan : Schedule 31676232422 31679507167 107588910792 107600554742 :=
  .leaf slice bounds.1

end Direct300.S9241
