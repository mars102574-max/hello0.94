import Direct300.Schedule

namespace Direct300.S5629

def slice : Slice := ⟨19731227886, 19734573514, 65530965538, 65542609490, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209102 := by decide +kernel

def plan : Schedule 19731227886 19734573514 65530965538 65542609490 :=
  .leaf slice bounds.1

end Direct300.S5629
