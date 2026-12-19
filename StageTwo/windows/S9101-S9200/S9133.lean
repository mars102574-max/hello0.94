import Direct300.Schedule

namespace Direct300.S9133

def slice : Slice := ⟨31322470437, 31325746829, 106331364255, 106343008206, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204775 := by decide +kernel

def plan : Schedule 31322470437 31325746829 106331364255 106343008206 :=
  .leaf slice bounds.1

end Direct300.S9133
