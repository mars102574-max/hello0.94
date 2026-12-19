import Direct300.Schedule

namespace Direct300.S7910

def slice : Slice := ⟨27303358361, 27306655026, 92090814133, 92102458085, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206042 := by decide +kernel

def plan : Schedule 27303358361 27306655026 92090814133 92102458085 :=
  .leaf slice bounds.1

end Direct300.S7910
