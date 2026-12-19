import Direct300.Schedule

namespace Direct300.S0479

def slice : Slice := ⟨1889473464, 1893217101, 5569823956, 5581455925, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233978 := by decide +kernel

def plan : Schedule 1889473464 1893217101 5569823956 5581455925 :=
  .leaf slice bounds.1

end Direct300.S0479
