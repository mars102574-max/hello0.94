import Direct300.Schedule

namespace Direct300.S8188

def slice : Slice := ⟨28219149145, 28222440916, 95327832069, 95339476018, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205736 := by decide +kernel

def plan : Schedule 28219149145 28222440916 95327832069 95339476018 :=
  .leaf slice bounds.1

end Direct300.S8188
