import Direct300.Schedule

namespace Direct300.S5667

def slice : Slice := ⟨19858343528, 19861688173, 65973435616, 65985079565, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209041 := by decide +kernel

def plan : Schedule 19858343528 19861688173 65973435616 65985079565 :=
  .leaf slice bounds.1

end Direct300.S5667
