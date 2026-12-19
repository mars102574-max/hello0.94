import Direct300.Schedule

namespace Direct300.S4022

def slice : Slice := ⟨14317090217, 14320485952, 46818768894, 46830413907, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212234 := by decide +kernel

def plan : Schedule 14317090217 14320485952 46818768894 46830413907 :=
  .leaf slice bounds.1

end Direct300.S4022
