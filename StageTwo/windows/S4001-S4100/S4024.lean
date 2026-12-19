import Direct300.Schedule

namespace Direct300.S4024

def slice : Slice := ⟨14323881648, 14327277308, 46842058915, 46853703925, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212229 := by decide +kernel

def plan : Schedule 14323881648 14327277308 46842058915 46853703925 :=
  .leaf slice bounds.1

end Direct300.S4024
