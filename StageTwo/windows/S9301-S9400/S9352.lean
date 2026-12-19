import Direct300.Schedule

namespace Direct300.S9352

def slice : Slice := ⟨32039636959, 32042910032, 108881389177, 108893033125, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204568 := by decide +kernel

def plan : Schedule 32039636959 32042910032 108881389177 108893033125 :=
  .leaf slice bounds.1

end Direct300.S9352
