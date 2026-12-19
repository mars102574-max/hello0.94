import Direct300.Schedule

namespace Direct300.S2131

def slice : Slice := ⟨7813494694, 7816988612, 24798056065, 24809701077, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 218370 := by decide +kernel

def plan : Schedule 7813494694 7816988612 24798056065 24809701077 :=
  .leaf slice bounds.1

end Direct300.S2131
