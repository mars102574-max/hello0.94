import Direct300.Schedule

namespace Direct300.S2762

def slice : Slice := ⟨10004714626, 10008167789, 32146057016, 32157702025, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215823 := by decide +kernel

def plan : Schedule 10004714626 10008167789 32146057016 32157702025 :=
  .leaf slice bounds.1

end Direct300.S2762
