import Direct300.Schedule

namespace Direct300.S5444

def slice : Slice := ⟨19111835152, 19115185666, 63376834898, 63388478848, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209408 := by decide +kernel

def plan : Schedule 19111835152 19115185666 63376834898 63388478848 :=
  .leaf slice bounds.1

end Direct300.S5444
