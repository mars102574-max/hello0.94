import Direct300.Schedule

namespace Direct300.S6419

def slice : Slice := ⟨22366571725, 22369898283, 74729685570, 74741329520, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207910 := by decide +kernel

def plan : Schedule 22366571725 22369898283 74729685570 74741329520 :=
  .leaf slice bounds.1

end Direct300.S6419
