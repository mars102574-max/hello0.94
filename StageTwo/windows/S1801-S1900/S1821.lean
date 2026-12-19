import Direct300.Schedule

namespace Direct300.S1821

def slice : Slice := ⟨6726578502, 6730097584, 21188103143, 21199748153, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219943 := by decide +kernel

def plan : Schedule 6726578502 6730097584 21188103143 21199748153 :=
  .leaf slice bounds.1

end Direct300.S1821
