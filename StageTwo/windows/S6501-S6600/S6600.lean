import Direct300.Schedule

namespace Direct300.S6600

def slice : Slice := ⟨22968315961, 22971638508, 76837240414, 76848884361, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207660 := by decide +kernel

def plan : Schedule 22968315961 22971638508 76837240414 76848884361 :=
  .leaf slice bounds.1

end Direct300.S6600
