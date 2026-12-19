import Direct300.Schedule

namespace Direct300.S7124

def slice : Slice := ⟨24706422564, 24709734142, 82938669899, 82950313851, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206974 := by decide +kernel

def plan : Schedule 24706422564 24709734142 82938669899 82950313851 :=
  .leaf slice bounds.1

end Direct300.S7124
