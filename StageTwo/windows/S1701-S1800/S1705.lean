import Direct300.Schedule

namespace Direct300.S1705

def slice : Slice := ⟨6317749844, 6321279568, 19837282049, 19848927059, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220608 := by decide +kernel

def plan : Schedule 6317749844 6321279568 19837282049 19848927059 :=
  .leaf slice bounds.1

end Direct300.S1705
