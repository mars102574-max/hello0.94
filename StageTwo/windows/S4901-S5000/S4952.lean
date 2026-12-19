import Direct300.Schedule

namespace Direct300.S4952

def slice : Slice := ⟨17460008260, 17463372700, 57648011793, 57659655742, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210278 := by decide +kernel

def plan : Schedule 17460008260 17463372700 57648011793 57659655742 :=
  .leaf slice bounds.1

end Direct300.S4952
