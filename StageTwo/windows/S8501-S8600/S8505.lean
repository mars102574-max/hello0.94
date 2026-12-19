import Direct300.Schedule

namespace Direct300.S8505

def slice : Slice := ⟨29261787220, 29265073627, 99018964028, 99030607978, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205401 := by decide +kernel

def plan : Schedule 29261787220 29265073627 99018964028 99030607978 :=
  .leaf slice bounds.1

end Direct300.S8505
