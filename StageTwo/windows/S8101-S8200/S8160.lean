import Direct300.Schedule

namespace Direct300.S8160

def slice : Slice := ⟨28126972525, 28130264781, 95001801484, 95013445434, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205766 := by decide +kernel

def plan : Schedule 28126972525 28130264781 95001801484 95013445434 :=
  .leaf slice bounds.1

end Direct300.S8160
