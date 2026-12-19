import Direct300.Schedule

namespace Direct300.S8319

def slice : Slice := ⟨28650224923, 28653514451, 96853189439, 96864833390, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205596 := by decide +kernel

def plan : Schedule 28650224923 28653514451 96853189439 96864833390 :=
  .leaf slice bounds.1

end Direct300.S8319
