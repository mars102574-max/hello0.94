import Direct300.Schedule

namespace Direct300.S0128

def slice : Slice := ⟨538571372, 542577322, 1480025015, 1491673527, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 250372 := by decide +kernel

def plan : Schedule 538571372 542577322 1480025015 1491673527 :=
  .leaf slice bounds.1

end Direct300.S0128
