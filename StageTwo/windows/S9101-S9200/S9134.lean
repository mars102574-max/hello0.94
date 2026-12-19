import Direct300.Schedule

namespace Direct300.S9134

def slice : Slice := ⟨31325746829, 31329023205, 106343008206, 106354652155, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204774 := by decide +kernel

def plan : Schedule 31325746829 31329023205 106343008206 106354652155 :=
  .leaf slice bounds.1

end Direct300.S9134
