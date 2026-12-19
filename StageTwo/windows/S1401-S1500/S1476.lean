import Direct300.Schedule

namespace Direct300.S1476

def slice : Slice := ⟨5506806507, 5510359772, 17170574890, 17182219900, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222080 := by decide +kernel

def plan : Schedule 5506806507 5510359772 17170574890 17182219900 :=
  .leaf slice bounds.1

end Direct300.S1476
