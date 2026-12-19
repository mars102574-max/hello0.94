import Direct300.Schedule

namespace Direct300.S0503

def slice : Slice := ⟨1979217827, 1982952596, 5848991227, 5860623195, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 233424 := by decide +kernel

def plan : Schedule 1979217827 1982952596 5848991227 5860623195 :=
  .leaf slice bounds.1

end Direct300.S0503
