import Direct300.Schedule

namespace Direct300.S8385

def slice : Slice := ⟨28867297423, 28870585834, 97621690103, 97633334049, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205526 := by decide +kernel

def plan : Schedule 28867297423 28870585834 97621690103 97633334049 :=
  .leaf slice bounds.1

end Direct300.S8385
