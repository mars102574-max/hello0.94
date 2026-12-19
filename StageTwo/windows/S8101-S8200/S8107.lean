import Direct300.Schedule

namespace Direct300.S8107

def slice : Slice := ⟨27952458088, 27955751266, 94384672168, 94396316116, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205824 := by decide +kernel

def plan : Schedule 27952458088 27955751266 94384672168 94396316116 :=
  .leaf slice bounds.1

end Direct300.S8107
