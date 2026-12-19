import Direct300.Schedule

namespace Direct300.S2329

def slice : Slice := ⟨8503882371, 8507362222, 27103767933, 27115412943, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217491 := by decide +kernel

def plan : Schedule 8503882371 8507362222 27103767933 27115412943 :=
  .leaf slice bounds.1

end Direct300.S2329
