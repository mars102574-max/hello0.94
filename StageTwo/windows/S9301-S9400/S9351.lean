import Direct300.Schedule

namespace Direct300.S9351

def slice : Slice := ⟨32036363871, 32039636959, 108869745229, 108881389177, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204568 := by decide +kernel

def plan : Schedule 32036363871 32039636959 108869745229 108881389177 :=
  .leaf slice bounds.1

end Direct300.S9351
