import Direct300.Schedule

namespace Direct300.S4182

def slice : Slice := ⟨14859938968, 14863328848, 48681970406, 48693615415, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211868 := by decide +kernel

def plan : Schedule 14859938968 14863328848 48681970406 48693615415 :=
  .leaf slice bounds.1

end Direct300.S4182
