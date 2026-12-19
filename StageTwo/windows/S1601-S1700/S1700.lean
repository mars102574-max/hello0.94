import Direct300.Schedule

namespace Direct300.S1700

def slice : Slice := ⟨6300099798, 6303629998, 19779057004, 19790702014, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220638 := by decide +kernel

def plan : Schedule 6300099798 6303629998 19779057004 19790702014 :=
  .leaf slice bounds.1

end Direct300.S1700
