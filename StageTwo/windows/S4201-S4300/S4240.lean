import Direct300.Schedule

namespace Direct300.S4240

def slice : Slice := ⟨15056493084, 15059880902, 49357380951, 49369025961, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211739 := by decide +kernel

def plan : Schedule 15056493084 15059880902 49357380951 49369025961 :=
  .leaf slice bounds.1

end Direct300.S4240
