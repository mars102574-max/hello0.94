import Direct300.Schedule

namespace Direct300.S8375

def slice : Slice := ⟨28834412380, 28837700960, 97505250607, 97516894557, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205537 := by decide +kernel

def plan : Schedule 28834412380 28837700960 97505250607 97516894557 :=
  .leaf slice bounds.1

end Direct300.S8375
