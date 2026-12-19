import Direct300.Schedule

namespace Direct300.S8108

def slice : Slice := ⟨27955751266, 27959044427, 94396316116, 94407960066, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205823 := by decide +kernel

def plan : Schedule 27955751266 27959044427 94396316116 94407960066 :=
  .leaf slice bounds.1

end Direct300.S8108
