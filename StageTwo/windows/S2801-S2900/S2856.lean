import Direct300.Schedule

namespace Direct300.S2856

def slice : Slice := ⟨10329069091, 10332517063, 33240687903, 33252332912, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215499 := by decide +kernel

def plan : Schedule 10329069091 10332517063 33240687903 33252332912 :=
  .leaf slice bounds.1

end Direct300.S2856
