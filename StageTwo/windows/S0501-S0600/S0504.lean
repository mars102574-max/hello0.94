import Direct300.Schedule

namespace Direct300.S0504

def slice : Slice := ⟨1982952596, 1986687006, 5860623195, 5872255167, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 233401 := by decide +kernel

def plan : Schedule 1982952596 1986687006 5860623195 5872255167 :=
  .leaf slice bounds.1

end Direct300.S0504
