import Direct300.Schedule

namespace Direct300.S4492

def slice : Slice := ⟨15909093072, 15912471965, 52291795064, 52303439014, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211181 := by decide +kernel

def plan : Schedule 15909093072 15912471965 52291795064 52303439014 :=
  .leaf slice bounds.1

end Direct300.S4492
