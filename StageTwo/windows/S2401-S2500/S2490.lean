import Direct300.Schedule

namespace Direct300.S2490

def slice : Slice := ⟨9063287335, 9066756676, 28978614451, 28990259461, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216834 := by decide +kernel

def plan : Schedule 9063287335 9066756676 28978614451 28990259461 :=
  .leaf slice bounds.1

end Direct300.S2490
