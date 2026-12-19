import Direct300.Schedule

namespace Direct300.S5568

def slice : Slice := ⟨19527095381, 19530442600, 64820684625, 64832328575, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209202 := by decide +kernel

def plan : Schedule 19527095381 19530442600 64820684625 64832328575 :=
  .leaf slice bounds.1

end Direct300.S5568
