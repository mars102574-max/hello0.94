import Direct300.Schedule

namespace Direct300.S4327

def slice : Slice := ⟨15351102169, 15354486950, 50370496773, 50382141782, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211549 := by decide +kernel

def plan : Schedule 15351102169 15354486950 50370496773 50382141782 :=
  .leaf slice bounds.1

end Direct300.S4327
