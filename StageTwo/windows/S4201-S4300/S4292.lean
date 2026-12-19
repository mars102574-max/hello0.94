import Direct300.Schedule

namespace Direct300.S4292

def slice : Slice := ⟨15232613015, 15235999010, 49962921440, 49974566451, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211625 := by decide +kernel

def plan : Schedule 15232613015 15235999010 49962921440 49974566451 :=
  .leaf slice bounds.1

end Direct300.S4292
