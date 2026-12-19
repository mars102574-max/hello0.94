import Direct300.Schedule

namespace Direct300.S1218

def slice : Slice := ⟨4586084053, 4589669160, 14166162460, 14177807470, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 224070 := by decide +kernel

def plan : Schedule 4586084053 4589669160 14166162460 14177807470 :=
  .leaf slice bounds.1

end Direct300.S1218
