import Direct300.Schedule

namespace Direct300.S7768

def slice : Slice := ⟨26835048708, 26838347944, 90437373320, 90449017268, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206203 := by decide +kernel

def plan : Schedule 26835048708 26838347944 90437373320 90449017268 :=
  .leaf slice bounds.1

end Direct300.S7768
