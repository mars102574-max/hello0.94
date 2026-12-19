import Direct300.Schedule

namespace Direct300.S2190

def slice : Slice := ⟨8019509465, 8022999047, 25485111622, 25496756632, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218099 := by decide +kernel

def plan : Schedule 8019509465 8022999047 25485111622 25496756632 :=
  .leaf slice bounds.1

end Direct300.S2190
