import Direct300.Schedule

namespace Direct300.S8372

def slice : Slice := ⟨28824546539, 28827835169, 97470318760, 97481962708, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205540 := by decide +kernel

def plan : Schedule 28824546539 28827835169 97470318760 97481962708 :=
  .leaf slice bounds.1

end Direct300.S8372
