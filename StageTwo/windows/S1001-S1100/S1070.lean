import Direct300.Schedule

namespace Direct300.S1070

def slice : Slice := ⟨4054403730, 4058006566, 12444318000, 12455949969, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225178 := by decide +kernel

def plan : Schedule 4054403730 4058006566 12444318000 12455949969 :=
  .leaf slice bounds.1

end Direct300.S1070
