import Direct300.Schedule

namespace Direct300.S1215

def slice : Slice := ⟨4575327907, 4578913427, 14131227430, 14142872441, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 224095 := by decide +kernel

def plan : Schedule 4575327907 4578913427 14131227430 14142872441 :=
  .leaf slice bounds.1

end Direct300.S1215
