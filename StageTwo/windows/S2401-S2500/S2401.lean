import Direct300.Schedule

namespace Direct300.S2401

def slice : Slice := ⟨8754260476, 8757735532, 27942208613, 27953853622, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217191 := by decide +kernel

def plan : Schedule 8754260476 8757735532 27942208613 27953853622 :=
  .leaf slice bounds.1

end Direct300.S2401
