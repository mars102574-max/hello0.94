import Direct300.Schedule

namespace Direct300.S0537

def slice : Slice := ⟨2106002866, 2109725834, 6244478192, 6256110162, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232686 := by decide +kernel

def plan : Schedule 2106002866 2109725834 6244478192 6256110162 :=
  .leaf slice bounds.1

end Direct300.S0537
