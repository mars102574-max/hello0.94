import Direct300.Schedule

namespace Direct300.S0786

def slice : Slice := ⟨3024093438, 3027749081, 9140838628, 9152470599, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228478 := by decide +kernel

def plan : Schedule 3024093438 3027749081 9140838628 9152470599 :=
  .leaf slice bounds.1

end Direct300.S0786
