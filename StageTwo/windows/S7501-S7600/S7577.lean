import Direct300.Schedule

namespace Direct300.S7577

def slice : Slice := ⟨26204556150, 26207858928, 88213378980, 88225022933, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206424 := by decide +kernel

def plan : Schedule 26204556150 26207858928 88213378980 88225022933 :=
  .leaf slice bounds.1

end Direct300.S7577
