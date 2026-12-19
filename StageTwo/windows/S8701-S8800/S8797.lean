import Direct300.Schedule

namespace Direct300.S8797

def slice : Slice := ⟨30220722193, 30224003847, 102418997255, 102430641206, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205104 := by decide +kernel

def plan : Schedule 30220722193 30224003847 102418997255 102430641206 :=
  .leaf slice bounds.1

end Direct300.S8797
