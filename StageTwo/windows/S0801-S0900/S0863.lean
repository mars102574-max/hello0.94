import Direct300.Schedule

namespace Direct300.S0863

def slice : Slice := ⟨3304953374, 3308592859, 10036500289, 10048132257, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 227468 := by decide +kernel

def plan : Schedule 3304953374 3308592859 10036500289 10048132257 :=
  .leaf slice bounds.1

end Direct300.S0863
