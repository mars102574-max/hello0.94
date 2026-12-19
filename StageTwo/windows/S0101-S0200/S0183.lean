import Direct300.Schedule

namespace Direct300.S0183

def slice : Slice := ⟨756796429, 760729392, 2120693259, 2132341773, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 245811 := by decide +kernel

def plan : Schedule 756796429 760729392 2120693259 2132341773 :=
  .leaf slice bounds.1

end Direct300.S0183
