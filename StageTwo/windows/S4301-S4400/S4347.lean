import Direct300.Schedule

namespace Direct300.S4347

def slice : Slice := ⟨15418791243, 15422175336, 50603396960, 50615041971, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211506 := by decide +kernel

def plan : Schedule 15418791243 15422175336 50603396960 50615041971 :=
  .leaf slice bounds.1

end Direct300.S4347
