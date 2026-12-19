import Direct300.Schedule

namespace Direct300.S7075

def slice : Slice := ⟨24544130588, 24547443154, 82368116380, 82379760331, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207036 := by decide +kernel

def plan : Schedule 24544130588 24547443154 82368116380 82379760331 :=
  .leaf slice bounds.1

end Direct300.S7075
