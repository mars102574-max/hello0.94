import Direct300.Schedule

namespace Direct300.S8011

def slice : Slice := ⟨27636231319, 27639526185, 93266853022, 93278496974, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205930 := by decide +kernel

def plan : Schedule 27636231319 27639526185 93266853022 93278496974 :=
  .leaf slice bounds.1

end Direct300.S8011
