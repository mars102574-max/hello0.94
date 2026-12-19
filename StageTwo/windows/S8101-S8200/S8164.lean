import Direct300.Schedule

namespace Direct300.S8164

def slice : Slice := ⟨28140141445, 28143433632, 95048377282, 95060021235, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205762 := by decide +kernel

def plan : Schedule 28140141445 28143433632 95048377282 95060021235 :=
  .leaf slice bounds.1

end Direct300.S8164
