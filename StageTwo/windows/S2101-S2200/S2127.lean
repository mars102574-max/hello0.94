import Direct300.Schedule

namespace Direct300.S2127

def slice : Slice := ⟨7799518277, 7803012494, 24751476027, 24763121039, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218389 := by decide +kernel

def plan : Schedule 7799518277 7803012494 24751476027 24763121039 :=
  .leaf slice bounds.1

end Direct300.S2127
