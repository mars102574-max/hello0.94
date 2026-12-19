import Direct300.Schedule

namespace Direct300.S9350

def slice : Slice := ⟨32033090767, 32036363871, 108858101277, 108869745229, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204569 := by decide +kernel

def plan : Schedule 32033090767 32036363871 108858101277 108869745229 :=
  .leaf slice bounds.1

end Direct300.S9350
