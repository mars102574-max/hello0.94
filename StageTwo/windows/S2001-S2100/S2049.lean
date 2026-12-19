import Direct300.Schedule

namespace Direct300.S2049

def slice : Slice := ⟨7526735982, 7530236147, 23843165295, 23854810304, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218761 := by decide +kernel

def plan : Schedule 7526735982 7530236147 23843165295 23854810304 :=
  .leaf slice bounds.1

end Direct300.S2049
