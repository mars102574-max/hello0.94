import Direct300.Schedule

namespace Direct300.S8798

def slice : Slice := ⟨30224003847, 30227285485, 102430641206, 102442285156, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205103 := by decide +kernel

def plan : Schedule 30224003847 30227285485 102430641206 102442285156 :=
  .leaf slice bounds.1

end Direct300.S8798
