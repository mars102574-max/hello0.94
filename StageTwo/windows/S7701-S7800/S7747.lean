import Direct300.Schedule

namespace Direct300.S7747

def slice : Slice := ⟨26765760514, 26769060135, 90192850382, 90204494330, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206227 := by decide +kernel

def plan : Schedule 26765760514 26769060135 90192850382 90204494330 :=
  .leaf slice bounds.1

end Direct300.S7747
