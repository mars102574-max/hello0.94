import Direct300.Schedule

namespace Direct300.S1458

def slice : Slice := ⟨5442828617, 5446383899, 16960964721, 16972609730, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222206 := by decide +kernel

def plan : Schedule 5442828617 5446383899 16960964721 16972609730 :=
  .leaf slice bounds.1

end Direct300.S1458
