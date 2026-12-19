import Direct300.Schedule

namespace Direct300.S8479

def slice : Slice := ⟨29176334818, 29179621657, 98716221344, 98727865295, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205428 := by decide +kernel

def plan : Schedule 29176334818 29179621657 98716221344 98727865295 :=
  .leaf slice bounds.1

end Direct300.S8479
