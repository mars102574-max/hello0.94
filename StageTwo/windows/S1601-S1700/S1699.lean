import Direct300.Schedule

namespace Direct300.S1699

def slice : Slice := ⟨6296569502, 6300099798, 19767411993, 19779057004, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220644 := by decide +kernel

def plan : Schedule 6296569502 6300099798 19767411993 19779057004 :=
  .leaf slice bounds.1

end Direct300.S1699
