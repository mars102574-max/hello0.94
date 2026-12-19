import Direct300.Schedule

namespace Direct300.S7256

def slice : Slice := ⟨25143378260, 25146687212, 84475671224, 84487315173, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206810 := by decide +kernel

def plan : Schedule 25143378260 25146687212 84475671224 84487315173 :=
  .leaf slice bounds.1

end Direct300.S7256
