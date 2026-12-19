import Direct300.Schedule

namespace Direct300.S8681

def slice : Slice := ⟨29839941380, 29843224901, 101068299125, 101079943075, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205221 := by decide +kernel

def plan : Schedule 29839941380 29843224901 101068299125 101079943075 :=
  .leaf slice bounds.1

end Direct300.S8681
