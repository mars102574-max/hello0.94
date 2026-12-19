import Direct300.Schedule

namespace Direct300.S4491

def slice : Slice := ⟨15905714146, 15909093072, 52280151115, 52291795064, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211183 := by decide +kernel

def plan : Schedule 15905714146 15909093072 52280151115 52291795064 :=
  .leaf slice bounds.1

end Direct300.S4491
