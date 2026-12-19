import Direct300.Schedule

namespace Direct300.S9371

def slice : Slice := ⟨32101822799, 32105095588, 109102624217, 109114268164, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204550 := by decide +kernel

def plan : Schedule 32101822799 32105095588 109102624217 109114268164 :=
  .leaf slice bounds.1

end Direct300.S9371
