import Direct300.Schedule

namespace Direct300.S5473

def slice : Slice := ⟨19208989147, 19212338883, 63714509432, 63726153383, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209359 := by decide +kernel

def plan : Schedule 19208989147 19212338883 63714509432 63726153383 :=
  .leaf slice bounds.1

end Direct300.S5473
