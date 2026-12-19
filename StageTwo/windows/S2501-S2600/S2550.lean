import Direct300.Schedule

namespace Direct300.S2550

def slice : Slice := ⟨9271337321, 9274802933, 29677315019, 29688960028, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216601 := by decide +kernel

def plan : Schedule 9271337321 9274802933 29677315019 29688960028 :=
  .leaf slice bounds.1

end Direct300.S2550
