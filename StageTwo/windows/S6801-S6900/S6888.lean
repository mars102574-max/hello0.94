import Direct300.Schedule

namespace Direct300.S6888

def slice : Slice := ⟨23924321537, 23927637943, 80190697840, 80202341790, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207276 := by decide +kernel

def plan : Schedule 23924321537 23927637943 80190697840 80202341790 :=
  .leaf slice bounds.1

end Direct300.S6888
