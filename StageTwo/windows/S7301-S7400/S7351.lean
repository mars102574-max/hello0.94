import Direct300.Schedule

namespace Direct300.S7351

def slice : Slice := ⟨25457641178, 25460948272, 85581846416, 85593490364, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206694 := by decide +kernel

def plan : Schedule 25457641178 25460948272 85581846416 85593490364 :=
  .leaf slice bounds.1

end Direct300.S7351
