import Direct300.Schedule

namespace Direct300.S7380

def slice : Slice := ⟨25553539038, 25556845570, 85919520949, 85931164896, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206659 := by decide +kernel

def plan : Schedule 25553539038 25556845570 85919520949 85931164896 :=
  .leaf slice bounds.1

end Direct300.S7380
