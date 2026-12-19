import Direct300.Schedule

namespace Direct300.S4436

def slice : Slice := ⟨15719821938, 15723202700, 51639733897, 51651377849, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211298 := by decide +kernel

def plan : Schedule 15719821938 15723202700 51639733897 51651377849 :=
  .leaf slice bounds.1

end Direct300.S4436
