import Direct300.Schedule

namespace Direct300.S1362

def slice : Slice := ⟨5100983227, 5104549747, 15843043815, 15854688826, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222908 := by decide +kernel

def plan : Schedule 5100983227 5104549747 15843043815 15854688826 :=
  .leaf slice bounds.1

end Direct300.S1362
