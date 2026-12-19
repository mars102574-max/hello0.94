import Direct300.Schedule

namespace Direct300.S9156

def slice : Slice := ⟨31397823563, 31401099602, 106599175092, 106610819040, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204753 := by decide +kernel

def plan : Schedule 31397823563 31401099602 106599175092 106610819040 :=
  .leaf slice bounds.1

end Direct300.S9156
