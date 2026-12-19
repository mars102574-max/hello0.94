import Direct300.Schedule

namespace Direct300.S4736

def slice : Slice := ⟨16732579217, 16735950254, 55132918719, 55144562670, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210690 := by decide +kernel

def plan : Schedule 16732579217 16735950254 55132918719 55144562670 :=
  .leaf slice bounds.1

end Direct300.S4736
