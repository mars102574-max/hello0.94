import Direct300.Schedule

namespace Direct300.S7238

def slice : Slice := ⟨25083813752, 25087123059, 84266080132, 84277724081, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206832 := by decide +kernel

def plan : Schedule 25083813752 25087123059 84266080132 84277724081 :=
  .leaf slice bounds.1

end Direct300.S7238
