import Direct300.Schedule

namespace Direct300.S6561

def slice : Slice := ⟨22838719543, 22842042945, 76383126384, 76394770335, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207713 := by decide +kernel

def plan : Schedule 22838719543 22842042945 76383126384 76394770335 :=
  .leaf slice bounds.1

end Direct300.S6561
