import Direct300.Schedule

namespace Direct300.S9099

def slice : Slice := ⟨31211063981, 31214340895, 105935469977, 105947113925, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204808 := by decide +kernel

def plan : Schedule 31211063981 31214340895 105935469977 105947113925 :=
  .leaf slice bounds.1

end Direct300.S9099
