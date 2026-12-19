import Direct300.Schedule

namespace Direct300.S8374

def slice : Slice := ⟨28831123783, 28834412380, 97493606657, 97505250607, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205538 := by decide +kernel

def plan : Schedule 28831123783 28834412380 97493606657 97505250607 :=
  .leaf slice bounds.1

end Direct300.S8374
