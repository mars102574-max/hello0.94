import Direct300.Schedule

namespace Direct300.S1367

def slice : Slice := ⟨5118814610, 5122380522, 15901268866, 15912913872, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 222870 := by decide +kernel

def plan : Schedule 5118814610 5122380522 15901268866 15912913872 :=
  .leaf slice bounds.1

end Direct300.S1367
