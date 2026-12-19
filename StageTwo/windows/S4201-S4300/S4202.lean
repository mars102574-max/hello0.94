import Direct300.Schedule

namespace Direct300.S4202

def slice : Slice := ⟨14927729773, 14931118938, 48914870595, 48926515603, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211823 := by decide +kernel

def plan : Schedule 14927729773 14931118938 48914870595 48926515603 :=
  .leaf slice bounds.1

end Direct300.S4202
