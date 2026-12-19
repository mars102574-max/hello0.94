import Direct300.Schedule

namespace Direct300.S6481

def slice : Slice := ⟨22572775930, 22576101101, 75451610432, 75463254384, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207824 := by decide +kernel

def plan : Schedule 22572775930 22576101101 75451610432 75463254384 :=
  .leaf slice bounds.1

end Direct300.S6481
