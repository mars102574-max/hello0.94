import Direct300.Schedule

namespace Direct300.S4203

def slice : Slice := ⟨14931118938, 14934508068, 48926515603, 48938160613, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211821 := by decide +kernel

def plan : Schedule 14931118938 14934508068 48926515603 48938160613 :=
  .leaf slice bounds.1

end Direct300.S4203
