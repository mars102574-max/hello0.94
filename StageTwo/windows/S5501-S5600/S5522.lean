import Direct300.Schedule

namespace Direct300.S5522

def slice : Slice := ⟨19373094852, 19376443284, 64285062952, 64296706902, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209277 := by decide +kernel

def plan : Schedule 19373094852 19376443284 64285062952 64296706902 :=
  .leaf slice bounds.1

end Direct300.S5522
