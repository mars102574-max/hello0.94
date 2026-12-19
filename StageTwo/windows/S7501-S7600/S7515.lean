import Direct300.Schedule

namespace Direct300.S7515

def slice : Slice := ⟨25999747149, 26003051096, 87491454119, 87503098067, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206497 := by decide +kernel

def plan : Schedule 25999747149 26003051096 87491454119 87503098067 :=
  .leaf slice bounds.1

end Direct300.S7515
