import Direct300.Schedule

namespace Direct300.S1670

def slice : Slice := ⟨6194149139, 6197682229, 19429706720, 19441351728, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220819 := by decide +kernel

def plan : Schedule 6194149139 6197682229 19429706720 19441351728 :=
  .leaf slice bounds.1

end Direct300.S1670
