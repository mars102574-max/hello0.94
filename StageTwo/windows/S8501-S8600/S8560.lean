import Direct300.Schedule

namespace Direct300.S8560

def slice : Slice := ⟨29442515030, 29445800528, 99659381247, 99671025196, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205344 := by decide +kernel

def plan : Schedule 29442515030 29445800528 99659381247 99671025196 :=
  .leaf slice bounds.1

end Direct300.S8560
