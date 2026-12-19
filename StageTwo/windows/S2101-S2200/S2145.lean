import Direct300.Schedule

namespace Direct300.S2145

def slice : Slice := ⟨7862402769, 7865895646, 24961086200, 24972731209, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218305 := by decide +kernel

def plan : Schedule 7862402769 7865895646 24961086200 24972731209 :=
  .leaf slice bounds.1

end Direct300.S2145
