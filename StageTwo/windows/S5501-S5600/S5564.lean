import Direct300.Schedule

namespace Direct300.S5564

def slice : Slice := ⟨19513706243, 19517053567, 64774108828, 64785752778, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209208 := by decide +kernel

def plan : Schedule 19513706243 19517053567 64774108828 64785752778 :=
  .leaf slice bounds.1

end Direct300.S5564
