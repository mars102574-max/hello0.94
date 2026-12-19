import Direct300.Schedule

namespace Direct300.S7635

def slice : Slice := ⟨26396086257, 26399387949, 88888728048, 88900371997, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206356 := by decide +kernel

def plan : Schedule 26396086257 26399387949 88888728048 88900371997 :=
  .leaf slice bounds.1

end Direct300.S7635
