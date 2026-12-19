import Direct300.Schedule

namespace Direct300.S5878

def slice : Slice := ⟨20563500654, 20566839973, 68430308941, 68441952893, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208708 := by decide +kernel

def plan : Schedule 20563500654 20566839973 68430308941 68441952893 :=
  .leaf slice bounds.1

end Direct300.S5878
