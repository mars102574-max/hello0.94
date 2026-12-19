import Direct300.Schedule

namespace Direct300.S9227

def slice : Slice := ⟨31630384406, 31633659363, 107425895500, 107437539450, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204685 := by decide +kernel

def plan : Schedule 31630384406 31633659363 107425895500 107437539450 :=
  .leaf slice bounds.1

end Direct300.S9227
