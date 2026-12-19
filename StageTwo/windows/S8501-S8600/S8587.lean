import Direct300.Schedule

namespace Direct300.S8587

def slice : Slice := ⟨29531217707, 29534502761, 99973767881, 99985411829, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205316 := by decide +kernel

def plan : Schedule 29531217707 29534502761 99973767881 99985411829 :=
  .leaf slice bounds.1

end Direct300.S8587
