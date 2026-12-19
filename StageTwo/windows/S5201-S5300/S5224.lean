import Direct300.Schedule

namespace Direct300.S5224

def slice : Slice := ⟨18374058491, 18377415056, 60815166030, 60826809980, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209786 := by decide +kernel

def plan : Schedule 18374058491 18377415056 60815166030 60826809980 :=
  .leaf slice bounds.1

end Direct300.S5224
