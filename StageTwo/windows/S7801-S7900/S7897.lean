import Direct300.Schedule

namespace Direct300.S7897

def slice : Slice := ⟨27260500089, 27263796987, 91939442791, 91951086741, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206057 := by decide +kernel

def plan : Schedule 27260500089 27263796987 91939442791 91951086741 :=
  .leaf slice bounds.1

end Direct300.S7897
