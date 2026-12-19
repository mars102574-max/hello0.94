import Direct300.Schedule

namespace Direct300.S1069

def slice : Slice := ⟨4050800736, 4054403730, 12432686029, 12444318000, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225188 := by decide +kernel

def plan : Schedule 4050800736 4054403730 12432686029 12444318000 :=
  .leaf slice bounds.1

end Direct300.S1069
