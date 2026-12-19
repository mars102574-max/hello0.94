import Direct300.Schedule

namespace Direct300.S2187

def slice : Slice := ⟨8009040285, 8012530084, 25450176595, 25461821604, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218113 := by decide +kernel

def plan : Schedule 8009040285 8012530084 25450176595 25461821604 :=
  .leaf slice bounds.1

end Direct300.S2187
