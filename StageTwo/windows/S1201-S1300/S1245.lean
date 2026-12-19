import Direct300.Schedule

namespace Direct300.S1245

def slice : Slice := ⟨4682834135, 4686415580, 14480577712, 14492222722, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223841 := by decide +kernel

def plan : Schedule 4682834135 4686415580 14480577712 14492222722 :=
  .leaf slice bounds.1

end Direct300.S1245
