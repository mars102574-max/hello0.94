import Direct300.Schedule

namespace Direct300.S1687

def slice : Slice := ⟨6254198490, 6257729936, 19627671880, 19639316891, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220716 := by decide +kernel

def plan : Schedule 6254198490 6257729936 19627671880 19639316891 :=
  .leaf slice bounds.1

end Direct300.S1687
