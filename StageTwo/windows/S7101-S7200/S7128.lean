import Direct300.Schedule

namespace Direct300.S7128

def slice : Slice := ⟨24719668754, 24722980252, 82985245697, 82996889649, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206969 := by decide +kernel

def plan : Schedule 24719668754 24722980252 82985245697 82996889649 :=
  .leaf slice bounds.1

end Direct300.S7128
