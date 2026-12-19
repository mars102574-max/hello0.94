import Direct300.Schedule

namespace Direct300.S2405

def slice : Slice := ⟨8768160308, 8771635102, 27988788651, 28000433660, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217175 := by decide +kernel

def plan : Schedule 8768160308 8771635102 27988788651 28000433660 :=
  .leaf slice bounds.1

end Direct300.S2405
