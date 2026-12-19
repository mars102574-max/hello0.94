import Direct300.Schedule

namespace Direct300.S6471

def slice : Slice := ⟨22539522999, 22542848392, 75335170938, 75346814886, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207838 := by decide +kernel

def plan : Schedule 22539522999 22542848392 75335170938 75346814886 :=
  .leaf slice bounds.1

end Direct300.S6471
