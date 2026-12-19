import Direct300.Schedule

namespace Direct300.S5124

def slice : Slice := ⟨18038258977, 18041618384, 59650771089, 59662415039, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209963 := by decide +kernel

def plan : Schedule 18038258977 18041618384 59650771089 59662415039 :=
  .leaf slice bounds.1

end Direct300.S5124
