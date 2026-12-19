import Direct300.Schedule

namespace Direct300.S2348

def slice : Slice := ⟨8569987996, 8573466566, 27325023115, 27336668123, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217411 := by decide +kernel

def plan : Schedule 8569987996 8573466566 27325023115 27336668123 :=
  .leaf slice bounds.1

end Direct300.S2348
