import Direct300.Schedule

namespace Direct300.S7376

def slice : Slice := ⟨25540312715, 25543619325, 85872945150, 85884589101, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206664 := by decide +kernel

def plan : Schedule 25540312715 25543619325 85872945150 85884589101 :=
  .leaf slice bounds.1

end Direct300.S7376
