import Direct300.Schedule

namespace Direct300.S9198

def slice : Slice := ⟨31535404046, 31538679444, 107088220968, 107099864916, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204713 := by decide +kernel

def plan : Schedule 31535404046 31538679444 107088220968 107099864916 :=
  .leaf slice bounds.1

end Direct300.S9198
