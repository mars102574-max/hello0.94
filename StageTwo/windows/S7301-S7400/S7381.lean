import Direct300.Schedule

namespace Direct300.S7381

def slice : Slice := ⟨25556845570, 25560152083, 85931164896, 85942808846, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206658 := by decide +kernel

def plan : Schedule 25556845570 25560152083 85931164896 85942808846 :=
  .leaf slice bounds.1

end Direct300.S7381
