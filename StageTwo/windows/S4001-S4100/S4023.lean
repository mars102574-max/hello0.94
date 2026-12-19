import Direct300.Schedule

namespace Direct300.S4023

def slice : Slice := ⟨14320485952, 14323881648, 46830413907, 46842058915, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212231 := by decide +kernel

def plan : Schedule 14320485952 14323881648 46830413907 46842058915 :=
  .leaf slice bounds.1

end Direct300.S4023
