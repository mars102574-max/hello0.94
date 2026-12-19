import Direct300.Schedule

namespace Direct300.S7519

def slice : Slice := ⟨26012962825, 26016266697, 87538029916, 87549673866, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206492 := by decide +kernel

def plan : Schedule 26012962825 26016266697 87538029916 87549673866 :=
  .leaf slice bounds.1

end Direct300.S7519
